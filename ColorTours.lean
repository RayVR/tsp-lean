import ColorWalk

/-!
# Three permutations with a common reserve

Start with permutations a and b of the rail labels.
In three new permutations, use each edge of a one time and each edge of b two times.
Assign each cycle of a to one walk for connectivity.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
    {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]
    (r : X) (L : I → List X) (hcover : ∀ x, ∃ i, x ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)

omit [DecidableEq I] in
private theorem color_charges (a b : Equiv.Perm I)
    (m : Fin 3 → Equiv.Perm I) (k : I → Fin 3)
    (hm : ∀ t i, m t i = if k i = t then a i else b i)
    (w : I → I → ℝ) :
    (∑ t, ∑ i, w i (m t i)) = (∑ i, w i (a i)) + 2 * ∑ i, w i (b i) := by
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he (t) : w i (m t i) =
      (if k i = t then w i (a i) - w i (b i) else 0) + w i (b i) := by
    rw [hm]
    split <;> ring
  simp [he, sum_add_distrib]
  ring

omit [DecidableEq I] in
private theorem color_total (g : I → Fin 3) (w : I → ℝ) :
    (∑ t, ∑ i ∈ univ.filter (fun i => g i = t), w i) = ∑ i, w i := by
  simp only [sum_filter]
  rw [sum_comm]
  simp

include hcover hL in
theorem color_tours (a b : Equiv.Perm I) (m : Fin 3 → Equiv.Perm I) (k g : I → Fin 3)
    (hm : ∀ t i, m t i = if k i = t then a i else b i)
    (hg : ∀ i, g (a i) = g i)
    (hc : ∀ t, ∀ f : I → Bool, (∀ i, f i = f (m t i)) →
      (∀ i, g i = t → f i = f (a i)) → ∀ i j, f i = f j) :
    ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
      ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
          4 * portValue r c L a b (fun _ => false) (fun _ => true)
            (fun _ => false) (fun _ => true) := by
  choose l hl hw using fun t => color_walk r L hcover hL (m t) a g hg t (hc t)
  refine ⟨l 0,l 1,l 2,hl 0,hl 1,hl 2,?_⟩
  intro c hs hz ht
  have h := sum_le_sum (s := univ) fun t _ => hw t c hs hz ht
  let w := fun i j => c (H r L i) (D r L j)
  have h₁ := color_total g (fun i => line c (L i))
  have h₂ := color_total g (fun i => w i (a i))
  have h₃ := color_charges a b m k hm w
  simp only [sum_add_distrib] at h
  rw [h₁, h₂, h₃, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_three] at h
  simp only [portValue, tip, Bool.false_eq_true, if_false, if_true]
  dsimp [w] at h
  linarith only [h]

#print axioms color_tours

end
end RailBridge
