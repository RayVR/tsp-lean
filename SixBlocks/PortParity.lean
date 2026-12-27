import SixBlocks.BoundaryHall
import TerminalSearch.Expansion

/-!
# Parity of the incoming ports

Fix an even prescription on six boundary edges. On the two classes
of the internal graph, choose opposite meanings of an outgoing edge.
One class order gives one or three incoming ports.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S A : Finset V}

/-- The parity of the six boundary bits is the only color constraint. -/
theorem incoming_ports (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hb : (border g S).card = 6)
    (hbip : ∃ z : V → Bool, ∀ e ∈ inside g S, z (g e).1 ≠ z (g e).2)
    (x : E → Bool) (hx : Even (∑ e ∈ border g S, (x e).toNat)) :
    ∃ (z : V → Bool) (R : Finset E),
      (∀ e ∈ inside g S, z (g e).1 ≠ z (g e).2) ∧ R ⊆ border g S ∧
      (R.card = 3 ∨ R.card = 1) ∧
      ∀ e ∈ border g S, e ∈ R ↔ x e ≠ z (pin g S e) := by
  obtain ⟨z,hz⟩ := hbip
  let A := S.filter fun v => z v
  have hs : A ⊆ S := filter_subset _ _
  have hall : across g S A = inside g S := by
    refine Subset.antisymm inter_subset_left ?_
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_inside.mp he
    refine mem_inter.mpr ⟨he,?_⟩
    have := hz e he
    simpa [mem_border,A,h₁,h₂] using this
  have ht : (border g S ∩ contacts g A).card = ∑ e ∈ border g S, (z (pin g S e)).toNat := by
    rw [← filter_mem_eq_inter,card_filter]
    refine sum_congr rfl fun e he => ?_
    simp only [pin_contact he hs,show pin g S e ∈ A ↔ z (pin g S e) by simp [A,pin_mem he]]
    cases z (pin g S e) <;> simp
  have hp := paid_counts hg hl S
  have ha := split_border g hs
  rw [ht,hall] at ha
  obtain ⟨k,hk⟩ := quartic_border_even g A (fun v _ => hg.degree v)
  obtain ⟨m,hm⟩ := hx
  let R := (border g S).filter fun e => x e ≠ z (pin g S e)
  have he : R.card + 2 * (∑ e ∈ border g S, (x e && z (pin g S e)).toNat) =
      (∑ e ∈ border g S, (x e).toNat) + ∑ e ∈ border g S, (z (pin g S e)).toNat := by
    simp only [R,card_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    cases x e <;> cases z (pin g S e) <;> rfl
  have hr : R ⊆ border g S := filter_subset _ _
  have := card_le_card hr
  by_cases h : R.card = 5
  · refine ⟨fun v => !z v,border g S \ R,fun e he => ?_,sdiff_subset,
      Or.inr (by rw [card_sdiff hr,hb,h]),fun e he => ?_⟩
    · simpa using hz e he
    simp [R,he]
  exact ⟨z,R,hz,hr,by omega,fun e he => by simp [R,he]⟩

#print axioms incoming_ports

/-- The two degrees are even. Only one specified row at one city
can have degree below two. -/
def Fits (g : E → V × V) (S : Finset V) (y : E → Bool) (u : V) (c : Bool) : Prop :=
  ∀ v ∈ S, ∀ b, Even (star g v ∩ color y b).card ∧
    ((star g v ∩ color y b).card < 2 → v = u ∧ b = c)

private theorem color_at (hg : Quartic g) (hs : Separated g S) (hb : (border g S).card = 6)
    (x : E → Bool) (z : V → Bool)
    (hz : ∀ e ∈ inside g S, z (g e).1 ≠ z (g e).2) (R : Finset E)
    (hr : R ⊆ border g S) (hc : R.card = 3 ∨ R.card = 1)
    (hx : ∀ e ∈ border g S, e ∈ R ↔ x e ≠ z (pin g S e))
    {e : E} (he : e ∈ border g S \ R) :
    ∃ y : E → Bool, (∀ i ∈ border g S, y i = x i) ∧ Fits g S y (pin g S e) (!z (pin g S e)) := by
  obtain ⟨t,ht,hd⟩ := hs.assign hg hb hr hc he
  let P := contacts g S \ R
  let y (a : E) := if a ∈ border g S then x a else z (t a)
  refine ⟨y,fun i hi => if_pos hi,fun v hv b => ?_⟩
  have hstar (a : E) (ha : a ∈ star g v) :
      y a = z v ↔ a ∈ P ∧ t a = v := by
    have hm : a ∈ contacts g S := mem_biUnion.mpr ⟨v,hv,ha⟩
    by_cases h : a ∈ border g S
    · have hu : ∀ w ∈ S, a ∈ star g w → pin g S a = w := by
        intro w hw hw'
        exact mem_singleton.mp ((pin_contact h (singleton_subset_iff.mpr hw)).mp
          (mem_biUnion.mpr ⟨w,mem_singleton_self _,hw'⟩))
      have h₁ : pin g S a = v := hu v hv ha
      have h₂ : a ∈ P ↔ x a = z v := by simp [P,hm,hx a h,h₁]
      rw [show y a = x a from if_pos h,← h₂]
      exact ⟨fun hp => ⟨hp,(hu _ (ht a hp).1 (ht a hp).2).symm.trans h₁⟩,And.left⟩
    have hp : a ∈ P := mem_sdiff.mpr ⟨hm,fun h' => h (hr h')⟩
    have ha' : a ∈ inside g S := by
      have : (g a).1 ∈ S ↔ (g a).2 ∈ S := by simpa [mem_border] using h
      have hh := (mem_contacts.mp hm).2
      exact mem_inside.mpr (by tauto)
    rw [show y a = z (t a) from if_neg h,and_iff_right hp]
    refine ⟨fun h' => ?_,fun h' => congrArg z h'⟩
    have hne := hz a ha'
    rcases (star_ends.mp (ht a hp).2).2 with h₁|h₁ <;>
      rcases (star_ends.mp ha).2 with h₂|h₂ <;>
      first | exact h₁.symm.trans h₂ | exact (hne (by rw [h₁,h₂];exact h')).elim |
        exact (hne (by rw [h₂,h₁];exact h'.symm)).elim
  have heq : star g v ∩ color y (z v) = P.filter fun a => t a = v := by
    ext a
    simp only [mem_inter,color,mem_filter,mem_univ,true_and]
    refine ⟨fun h => (hstar a h.1).mp h.2,fun h => ?_⟩
    have ha := (ht a h.1).2
    rw [h.2] at ha
    exact ⟨ha,(hstar a ha).mpr h⟩
  have hcount := hd v hv
  change (P.filter fun a => t a = v).card = _ at hcount
  rw [← heq] at hcount
  by_cases heq' : b = z v
  · subst b
    rw [hcount]
    split <;> exact ⟨by decide,fun h => by omega⟩
  have hnot : b = !z v := Bool.eq_not_of_ne heq'
  have hadd : (star g v ∩ color y (z v)).card + (star g v ∩ color y b).card = 4 := by
    rw [← hg.degree v,← filter_mem_eq_inter,← filter_mem_eq_inter,card_filter,card_filter,
      ← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ => 1) fun a _ => ?_).trans (by simp)
    rw [hnot]
    cases z v <;> cases hy : y a <;> simp [color,hy]
  split at hcount
  · next ht =>
      have hzero : (star g v ∩ color y b).card = 0 := by omega
      rw [hzero]
      refine ⟨Even.zero,fun _ => ⟨ht.2.symm,?_⟩⟩
      rw [ht.2]
      exact hnot
  have htwo : (star g v ∩ color y b).card = 2 := by omega
  rw [htwo]
  exact ⟨even_two,by omega⟩

/-- Three arbitrary even prescriptions have extensions with distinct
exceptional cities. The prescriptions can coincide. -/
theorem Separated.extend_three (hs : Separated g S) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hb : (border g S).card = 6)
    (hbip : ∃ z : V → Bool, ∀ e ∈ inside g S, z (g e).1 ≠ z (g e).2)
    (x : Fin 3 → E → Bool) (hx : ∀ j, Even (∑ e ∈ border g S, (x j e).toNat)) :
    ∃ (y : Fin 3 → E → Bool) (u : Fin 3 → V) (c : Fin 3 → Bool),
      (∀ j e, e ∈ border g S → y j e = x j e) ∧ Function.Injective u ∧
      ∀ j, u j ∈ S ∧ Fits g S (y j) (u j) (c j) := by
  choose z R hz hr hc he using fun j => incoming_ports hg hl hb hbip (x j) (hx j)
  let T j := border g S \ R j
  have hall (A : Finset (Fin 3)) : A.card ≤ (A.biUnion T).card := by
    rcases A.eq_empty_or_nonempty with h|⟨j,hj⟩
    · simp [h]
    have h₁ := (card_le_univ A).trans_eq (Fintype.card_fin 3)
    have h₂ : 3 ≤ (T j).card := by
      unfold T
      rw [card_sdiff (hr j),hb]
      have := hc j
      omega
    exact (h₁.trans h₂).trans (card_le_card (subset_biUnion_of_mem T hj))
  obtain ⟨a,hi,ha⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hall
  choose y hy hf using fun j => color_at hg hs hb (x j) (z j) (hz j) (R j)
    (hr j) (hc j) (he j) (ha j)
  have hmem (j) : a j ∈ border g S := (mem_sdiff.mp (ha j)).1
  exact ⟨y,fun j => pin g S (a j),fun j => !z j (pin g S (a j)),hy,
    fun i j h => hi (hs.distinct hg hb (hmem i) (hmem j) h),fun j => ⟨pin_mem (hmem j),hf j⟩⟩

#print axioms Separated.extend_three

end
end RailBridge.SixBlock
