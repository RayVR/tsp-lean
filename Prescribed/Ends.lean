import Prescribed.Partition
import CycleMidpoint.Blocks
import DescentDegree
import PairLift

/-!
# The four contacts of a root

Each root edge gives a distinct contact. A set of an even number of root edges
has the same parity sum as the corresponding contact set.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {M : V → Finset E} {A : Finset V}


omit [Fintype V] [DecidableEq E] in
theorem other_inter (hl : ∀ e, (g e).1 ≠ (g e).2) {e : E} (h : e ∈ star g r) :
    r ≠ otherEnd g r e ∧ e ∈ star g (otherEnd g r e) := by
  rcases (CycleMidpoint.star_iff hl).mp h with h₁|h₁
  · have he : r ≠ (g e).2 := h₁ ▸ hl e
    simp [otherEnd,h₁,he,CycleMidpoint.star_iff hl]
  have he : (g e).1 ≠ r := h₁ ▸ hl e
  simp [otherEnd,h₁,he,he.symm,CycleMidpoint.star_iff hl]

theorem contact_image (hl : ∀ e, (g e).1 ≠ (g e).2) (r : V) :
    (star g r).image (otherEnd g r) = univ.filter (Touch g r) := by
  ext v
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨e,he,rfl⟩
    obtain ⟨hne,hi⟩ := other_inter hl he
    exact ⟨hne,e,mem_inter.mpr ⟨he,hi⟩⟩
  rintro ⟨hne,e,he⟩
  refine ⟨e,(mem_inter.mp he).1,?_⟩
  rcases star_inter_ends hne he with ⟨h,h'⟩|⟨h,h'⟩ <;>
    simp [otherEnd,h,h',hne.symm]

theorem contact_inj (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (r : V) :
    Set.InjOn (otherEnd g r) (star g r : Finset E) := by
  intro e he j hj hh
  obtain ⟨hne,hi⟩ := other_inter hl (show e ∈ star g r from he)
  have hi' := (other_inter hl (show j ∈ star g r from hj)).2
  rw [← hh] at hi'
  exact card_le_one.mp (SixCuts.simple hg h6 hn _ _ hne) e (mem_inter.mpr ⟨he,hi⟩) j
    (mem_inter.mpr ⟨hj,hi'⟩)

theorem contacts_card (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (r : V) :
    (univ.filter (Touch g r)).card = 4 := by
  rw [← contact_image hl r,card_image_of_injOn (contact_inj hg hl h6 hn r),hg.degree]

theorem parity_at_root (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) {F : Finset E} (hf : F ⊆ star g r)
    (he : Even F.card) (z : V → ZMod 2) :
    (∑ e ∈ F, (z (g e).1 + z (g e).2)) = ∑ v ∈ F.image (otherEnd g r), z v := by
  have hi : Set.InjOn (otherEnd g r) (F : Set E) :=
    (contact_inj hg hl h6 hn r).mono (show (F : Set E) ⊆ star g r from hf)
  have he' : (F.card : ZMod 2) = 0 := (ZMod.eq_zero_iff_even).mpr he
  rw [sum_image hi]
  calc
    _ = ∑ e ∈ F, (z r + z (otherEnd g r e)) := by
      refine sum_congr rfl fun e h => ?_
      rcases (CycleMidpoint.star_iff hl).mp (hf h) with h₁|h₁
      · simp [otherEnd,h₁]
      simp [otherEnd,h₁,show (g e).1 ≠ r from (hl e).trans_eq h₁,add_comm]
    _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,he',zero_mul,zero_add]

#print axioms parity_at_root

end
end RailBridge.Paired
