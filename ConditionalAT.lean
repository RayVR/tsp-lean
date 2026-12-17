import DirectedSystems
import Mathlib.Tactic

/-!
A quadratic test on a `DirectedSOS` moment functional gives a point in `ATbal`.
Each arc in the base set `S` has mass equal to the total weight `q`.
-/

namespace DirectedGap

private theorem union_shift {α : Type*} [DecidableEq α] (S A B : Finset α) :
    (S ∪ A) ∪ (S ∪ B) = S ∪ (A ∪ B) := by
  ext e
  simp only [Finset.mem_union]
  tauto

private theorem sum_mul_outMass {V I : Type} [Fintype V] [Fintype I]
    (f : V → Bool) (c : I → I → ℝ) (g : I → I → V → V → ℝ) :
    (∑ i, ∑ j, c i j * outMass f (g i j)) =
      outMass f (fun u v => ∑ i, ∑ j, c i j * g i j u v) := by
  unfold outMass
  calc
    (∑ i, ∑ j, c i j * ∑ u, ∑ v, if f u = true ∧ f v = false then g i j u v else 0)
        = ∑ i, ∑ j, ∑ u, ∑ v, if f u = true ∧ f v = false then c i j * g i j u v else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    _ = ∑ u, ∑ v, ∑ i, ∑ j, if f u = true ∧ f v = false then c i j * g i j u v else 0 := by
            trans ∑ i, ∑ u, ∑ j, ∑ v, if f u = true ∧ f v = false then c i j * g i j u v else 0
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            trans ∑ u, ∑ i, ∑ j, ∑ v, if f u = true ∧ f v = false then c i j * g i j u v else 0
            · exact Finset.sum_comm
            refine Finset.sum_congr rfl fun u _ => ?_
            trans ∑ i, ∑ v, ∑ j, if f u = true ∧ f v = false then c i j * g i j u v else 0
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            exact Finset.sum_comm
    _ = ∑ u, ∑ v, if f u = true ∧ f v = false then ∑ i, ∑ j, c i j * g i j u v else 0 := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            split_ifs <;> simp

/-- A quadratic test on `DirectedSOS` gives a point in `ATbal` with full mass on `S`. -/
theorem conditional_at {V : Type} [Fintype V] [DecidableEq V] {r d : ℕ}
    {y : Finset (V × V) → ℝ} (hy : DirectedSOS r y) (S : Finset (V × V))
    (hr : d + S.card + 1 ≤ r) {I : Type} [Fintype I] (U : I → Finset (V × V))
    (w : I → ℝ) (hU : ∀ i, (U i).card ≤ d) :
    let q := ∑ i, ∑ j, w i * w j * y (S ∪ (U i ∪ U j))
    let x := fun a b => ∑ i, ∑ j, w i * w j * y (insert (a,b) (S ∪ (U i ∪ U j)))
    ATbal q x ∧ (∀ a, (∑ b, x a b) = q) ∧ (∀ b, (∑ a, x a b) = q) ∧ ∀ e ∈ S, x e.1 e.2 = q := by
  intro q x
  let T : I → Finset (V × V) := fun i => S ∪ U i
  have hT : ∀ i, (T i).card ≤ r - 1 := by
    intro i
    have h1 : (T i).card ≤ S.card + (U i).card := Finset.card_union_le S (U i)
    have h2 := hU i
    omega
  have hTr : ∀ i, (T i).card ≤ r := fun i => (hT i).trans (Nat.sub_le r 1)
  have hdeg : ∀ i j, (S ∪ (U i ∪ U j)).card ≤ 2 * r - 1 := by
    intro i j
    have h1 : (S ∪ (U i ∪ U j)).card ≤ (T i).card + (T j).card := by
      rw [← union_shift]
      exact Finset.card_union_le (T i) (T j)
    have h2 := hT i
    have h3 := hT j
    omega
  have hq : 0 ≤ q := by
    simpa only [q, T, union_shift] using hy.psd I T w hTr
  have hbox : ∀ u v, 0 ≤ x u v ∧ x u v ≤ q := by
    intro u v
    constructor
    · simpa only [x, T, union_shift] using hy.lower_box (u, v) I T w hT
    · have hup := hy.upper_box (u, v) I T w hT
      have heq :
          (∑ i, ∑ j, w i * w j * (y (T i ∪ T j) - y (insert (u, v) (T i ∪ T j)))) =
            q - x u v := by
        simp only [q, x, T, union_shift, mul_sub, Finset.sum_sub_distrib]
      rw [heq] at hup
      exact sub_nonneg.mp hup
  have hloop : ∀ u, x u u = 0 := by
    intro u
    dsimp only [x]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [(hy.degree (S ∪ (U i ∪ U j)) (hdeg i j) u).1, mul_zero]
  have hrow : ∀ a, (∑ b, x a b) = q := by
    intro a
    dsimp only [x, q]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, (hy.degree (S ∪ (U i ∪ U j)) (hdeg i j) a).2.1]
  have hcol : ∀ b, (∑ a, x a b) = q := by
    intro b
    dsimp only [x, q]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, (hy.degree (S ∪ (U i ∪ U j)) (hdeg i j) b).2.2]
  have hbal : ∀ u, (∑ v, x u v) = ∑ v, x v u := fun u => (hrow u).trans (hcol u).symm
  have hout : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
      q ≤ ∑ u, ∑ v, if f u = true ∧ f v = false then x u v else 0 := by
    intro f hf
    have hpsd := hy.cuts f hf I T w hT
    have heq :
        (∑ i, ∑ j, w i * w j *
            (outMass f (fun u v => y (insert (u, v) (T i ∪ T j))) - y (T i ∪ T j))) =
          outMass f x - q := by
      simp_rw [T, union_shift, mul_sub, Finset.sum_sub_distrib]
      congr 1
      exact sum_mul_outMass f (fun i j => w i * w j)
        (fun i j u v => y (insert (u, v) (S ∪ (U i ∪ U j))))
    rw [heq] at hpsd
    exact sub_nonneg.mp hpsd
  have hin : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
      q ≤ ∑ u, ∑ v, if f u = false ∧ f v = true then x u v else 0 := by
    intro f hf
    obtain ⟨u, v, huv⟩ := hf
    have hfc : ∃ u v, (!f u) ≠ (!f v) := ⟨u, v, by simpa using huv⟩
    have h := hout (fun v => !f v) hfc
    simpa only [Bool.not_eq_true', Bool.not_eq_false'] using h
  have hS : ∀ e ∈ S, x e.1 e.2 = q := by
    intro e he
    dsimp only [x, q]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmem : (e.1, e.2) ∈ S ∪ (U i ∪ U j) := Finset.mem_union_left (U i ∪ U j) he
    rw [Finset.insert_eq_of_mem hmem]
  exact ⟨⟨hq, hbox, hloop, hbal, hout, hin⟩, hrow, hcol, hS⟩

#print axioms conditional_at

end DirectedGap
