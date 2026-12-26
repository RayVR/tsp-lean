import TenCutColors
import OddCutPoint

/-!
# The size of a missed shore

A cut missed by a factor has even sides in a bipartite graph.
On a cut of size ten, two adjacent vertices on one side cannot
each have two edges of the cut if both sides have six or more vertices.
A sum along the factor then excludes a side of size six.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open CycleMidpoint
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {f : V → Bool} {A : Finset E}

theorem regular_two (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : ∀ v, (A ∩ star g v).card = 2) (q : V → ℕ) :
    (∑ e ∈ A, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v := by
  rw [star_degree hl,mul_sum]
  simp only [ha]

omit [Fintype V] in
theorem pins_two (hg : Quartic g) (ha : ∀ v, (A ∩ star g v).card = 2)
    (h : ∀ e ∈ A, f (g e).1 = f (g e).2) (v : V) : (pins g v f).card ≤ 2 := by
  have hs : pins g v f ⊆ star g v \ A :=
    fun e he => mem_sdiff.mpr ⟨(mem_filter.mp he).1,fun h' => (mem_filter.mp he).2 (h e h')⟩
  have hc := card_inter_add_card_sdiff (star g v) A
  rw [inter_comm,ha,hg.degree] at hc
  exact (card_le_card hs).trans (by omega)

private theorem pins_sum (hl : ∀ e, (g e).1 ≠ (g e).2) (f : V → Bool) (b : Bool) :
    ∑ v ∈ side f b, (pins g v f).card = boundary g f := by
  let S := univ.filter fun e => f (g e).1 ≠ f (g e).2
  have hp (v) : S ∩ star g v = pins g v f := by ext; simp [pins,S,and_comm]
  have h := star_degree hl S (fun v => if f v = b then 1 else 0)
  simp only [hp,mul_ite,mul_zero,mul_one,← sum_filter] at h
  refine h.symm.trans ?_
  rw [boundary]
  unfold S
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  cases f (g e).1 <;> cases f (g e).2 <;> cases b <;> decide

theorem half_side {z : V → Bool} (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (ha : ∀ v, (A ∩ star g v).card = 2) (h : ∀ e ∈ A, f (g e).1 = f (g e).2)
    (b : Bool) :
    (∑ e ∈ A, if f (g e).1 = b then 1 else 0) = (side f b).card ∧
    (side f b).card = 2 * ((side f b).filter fun v => z v = true).card := by
  have hreg := regular_two (fun e h => hz e (congrArg z h)) ha
  have hc : (∑ e ∈ A, if f (g e).1 = b then 1 else 0) = (side f b).card := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [side,card_filter,← hreg,mul_sum]
    apply sum_congr rfl
    intro e he
    rw [h e he,two_mul]
  refine ⟨hc,?_⟩
  let q (v) : ℕ := if f v = b ∧ z v = true then 1 else 0
  have he : (side f b).card = 2 * ∑ v, q v := by
    rw [← hc,← hreg]
    apply sum_congr rfl
    intro e he
    unfold q
    rw [h e he]
    have hh := hz e
    revert hh
    generalize z (g e).1 = x
    generalize z (g e).2 = y
    generalize f (g e).2 = a
    cases x <;> cases y <;> cases a <;> cases b <;> decide
  simpa only [q,side,filter_filter,card_filter] using he

private theorem smaller_side (v : V) (f : V → Bool) (b : Bool) :
    (side f b).card ≤ (side (change v f) b).card + 1 := by
  apply le_trans _ (card_insert_le v _)
  apply card_le_card
  intro x hx
  by_cases h : x = v
  · exact mem_insert.mpr (Or.inl h)
  exact mem_insert_of_mem (by simpa [side,change,h] using hx)

private theorem no_adjacent (hg : Quartic g) (hw : CutBound g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hs : ∀ b, 6 ≤ (side f b).card)
    (hb : boundary g f ≤ 10) (e : E) (he : f (g e).1 = f (g e).2)
    (h₁ : (pins g (g e).1 f).card = 2) (h₂ : (pins g (g e).2 f).card = 2) : False := by
  let u := (g e).1
  let v := (g e).2
  have hn : u ≠ v := hl e
  have hh : insert e (pins g v f) ⊆ pins g v (change u f) := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact mem_filter.mpr ⟨(star_iff hl).mpr (Or.inr rfl),
        (change_crosses ((star_iff hl).mpr (Or.inl rfl))).mpr he⟩
    obtain ⟨hv,hc⟩ := mem_filter.mp ha
    apply mem_filter.mpr
    refine ⟨hv,?_⟩
    have hp : (g a).1 ≠ u ∧ (g a).2 ≠ u := by
      change f u = f v at he
      rcases (star_iff hl).mp hv with h|h
      · exact ⟨h ▸ hn.symm,fun k => hc (by rw [h,k,he])⟩
      · exact ⟨fun k => hc (by rw [k,h,he]),h ▸ hn.symm⟩
    simpa only [change,hp.1,hp.2,if_false] using hc
  have ht := card_le_card hh
  rw [card_insert_of_not_mem (show e ∉ pins g v f from fun h => (mem_filter.mp h).2 he)] at ht
  have h₃ := change_boundary u f hg
  have h₄ := change_boundary v (change u f) hg
  have h₅ := hw (change v (change u f)) 4 (by decide) le_rfl (fun b => by
    have := smaller_side u f b
    have := smaller_side v (change u f) b
    have := hs b
    omega)
  change (pins g u f).card = 2 at h₁
  change (pins g v f).card = 2 at h₂
  omega

private theorem large_enough {z : V → Bool} (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hg : Quartic g) (hw : CutBound g) (ha : ∀ v, (A ∩ star g v).card = 2)
    (h : ∀ e ∈ A, f (g e).1 = f (g e).2)
    (hf : PathSubtour.Nonconstant f) :
    (∀ b, 6 ≤ (side f b).card) ∧ 10 ≤ boundary g f := by
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  have he (b) : boundary g f ≤ 2 * (side f b).card := by
    rw [← pins_sum hl f b,mul_comm]
    simpa using sum_le_sum (s := side f b) (fun v _ => pins_two hg ha h v)
  have h₂ (b) : 2 ≤ (side f b).card := by have := he b; have := hg.cuts f hf; omega
  have h₃ (b) : 3 ≤ (side f b).card := by have := he b; have := hw f 2 (by decide) (by decide) h₂; omega
  have h₄ (b) : 4 ≤ (side f b).card := by have := he b; have := hw f 3 (by decide) (by decide) h₃; omega
  have h₅ := hw f 4 (by decide) le_rfl h₄
  refine ⟨fun b => ?_,h₅⟩
  have := he b
  have hi := (half_side hz ha h b).2
  omega

/-- A factor can miss a cut below twelve only at size ten.
Each side then has eight or more vertices. -/
theorem missed_size {z : V → Bool} (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hg : Quartic g) (hw : CutBound g) (ha : ∀ v, (A ∩ star g v).card = 2)
    (h : ∀ e ∈ A, f (g e).1 = f (g e).2)
    (hf : PathSubtour.Nonconstant f) (hb : boundary g f < 12) :
    boundary g f = 10 ∧ ∀ b, 8 ≤ (side f b).card := by
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  obtain ⟨hs,h₁⟩ := large_enough hz hg hw ha h hf
  have he : boundary g f = 10 := by
    have := CyclePorts.boundary_add_two_mul_internal g (hg.regular hl) f
    omega
  refine ⟨he,?_⟩
  intro b
  let q (v) := if f v = b then (pins g v f).card else 0
  have hq : (∑ v, q v) = 10 := by
    unfold q
    rw [← sum_filter]
    exact (pins_sum hl f b).trans he
  have ht (e) (he' : e ∈ A) : q (g e).1 + q (g e).2 ≤
      3 * (if f (g e).1 = b then 1 else 0) := by
    have hh := h e he'
    by_cases hfb : f (g e).1 = b
    · have hfb' := hh.symm.trans hfb
      simp only [q,hfb,hfb',if_true,mul_one]
      have h₂ := pins_two hg ha h (g e).1
      have h₃ := pins_two hg ha h (g e).2
      change (pins g (g e).1 f).card + (pins g (g e).2 f).card ≤ 3
      by_contra! hbad
      exact no_adjacent hg hw hl hs he.le e hh (by omega) (by omega)
    simp [q,← hh,hfb]
  have hu := sum_le_sum ht
  obtain ⟨he',hi⟩ := half_side hz ha h b
  rw [regular_two hl ha,hq,← mul_sum,he'] at hu
  omega

#print axioms missed_size

end
end RailBridge.Paired.Ten
