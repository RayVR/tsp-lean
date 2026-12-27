import SixBlocks.Wiring
import RepairTours
import RegularGraphPoint

/-!
# Complementary pairs with disjoint repairs

Each edge starts in one row of each pair. An edge can supply two more
copies in at most one row. A prescribed set of edges needs no repair.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank FractionalCuts TSPRealTours

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq D] {k : ℕ}
    {g : D → V × V} {p : Fin k → D → Bool} {Z : Fin k × Bool → Finset D}

/-- Each binary assignment and its complement have even degrees.
The repairs connect the rows and use each edge at most one time. -/
structure Repaired (g : D → V × V) (p : Fin k → D → Bool)
    (Z : Fin k × Bool → Finset D) : Prop where
  even : ∀ j b, EvenState g (color (p j) b)
  connected : ∀ j, Connected g (color (p j.1) j.2 ∪ Z j)
  once : ∀ e, copies Z e ≤ 1

omit [Fintype V] in
theorem pair_count {I : Type} [Fintype I] (p : I → D → Bool) (e : D) :
    copies (fun i : I × Bool => color (p i.1) i.2) e = Fintype.card I := by
  have h (j : I) : (∑ b : Bool, if e ∈ color (p j) b then 1 else 0 : ℕ) = 1 := by
    cases he : p j e <;> simp [color,he]
  rw [copies,Fintype.sum_prod_type]
  simp only [h,sum_const,card_univ,smul_eq_mul,mul_one]

omit [Fintype V] in
theorem Repaired.reindex {A : Type} [Fintype A] [DecidableEq A] (h : Repaired g p Z) (a : A ≃ D) :
    Repaired (g ∘ a) (fun j => p j ∘ a) (fun j => univ.filter fun e => a e ∈ Z j) := by
  constructor
  · intro j b f
    have he := h.even j b f
    simp only [color,sum_filter] at he ⊢
    exact (Equiv.sum_comp a _).trans he
  · intro j f hf
    apply h.connected j f
    intro e he
    obtain ⟨w,rfl⟩ := a.surjective e
    exact hf w (by simpa [color] using he)
  · intro e
    simpa [copies] using h.once (a e)

theorem Repaired.tours [DecidableEq V] [Nontrivial V]
    (h : Repaired g p Z) (hk : 0 < k) (R : Finset D)
    (hr : ∀ e ∈ R, copies Z e = 0) (r : V) :
    ∃ L : Fin k × Bool → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (L i) r) + 2 * (∑ e ∈ R, c (g e).1 (g e).2) ≤
        (2 * k + 4) * objective c (graphPoint 4 g) := by
  let S (j : Fin k × Bool) := color (p j.1) j.2
  let b (e) := k + 2 * (if e ∈ R then 0 else 1)
  have hall : Connected g univ := connected_mono (h.connected (⟨0,hk⟩,false)) (subset_univ _)
  have hb (e) : copies S e + 2 * copies Z e ≤ b e := by
    rw [show copies S e = k by simpa using pair_count p e]
    by_cases he : e ∈ R
    · simp [b,he,hr e he]
    simp only [b,if_neg he]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (h.once e)) k
  obtain ⟨hb₁,hb₂⟩ := (repair_iff (S := S) (b := b) hall).mpr ⟨Z,h.connected,hb⟩
  obtain ⟨L,hL,hw⟩ := repair_tours (S := S) (b := b) r hall (fun j => h.even j.1 j.2) hb₁ hb₂
  refine ⟨L,hL,fun c cs cz cn ct => ?_⟩
  let w (e) := c (g e).1 (g e).2
  have hh : (∑ e, (b e : ℝ) * w e) + 2 * (∑ e ∈ R, w e) =
      (k + 2 : ℝ) * ∑ e, w e := by
    rw [← inter_univ R,inter_comm,← filter_mem_eq_inter,sum_filter,mul_sum,mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ R <;> simp [b,he]
    ring
  refine le_trans (add_le_add_right (hw c cs cz cn ct) _) (hh.le.trans ?_)
  rw [graphPoint_cost _ _ _ cs]
  change (k + 2 : ℝ) * ∑ e, w e ≤ (2 * k + 4 : ℝ) * (2 / (4 : ℕ) * ∑ e, w e)
  norm_num
  exact le_of_eq (by ring)

#print axioms pair_count
#print axioms Repaired.reindex
#print axioms Repaired.tours

end
end RailBridge.SixBlock
