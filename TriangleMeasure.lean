import TripleResidue

/-!
# A measure on triples

The sum assigns weight three times the symmetric entry to each unordered triple.
All six permutations give the same entry.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def weigh (U : V → V → V → ℝ) : (V → V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := payment U f / 2
  map_add' f g := by
    change payment U (fun i j k => f i j k + g i j k) / 2 = _
    rw [payment_add,add_div]
  map_smul' r f := by
    simp only [payment,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_assoc, ← mul_sum, mul_div_assoc]

def hits (S : Finset V) (a b c : V) : ℕ :=
  (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) + (if c ∈ S then 1 else 0)

def sends (S : Finset V) (a b c : V) : ℝ := if hits S a b c = 1 then 1 else 0

def contained (S : Finset V) (a b c : V) : ℝ := if hits S a b c = 3 then 1 else 0

def spare (U : V → V → V → ℝ) (S : Finset V) : ℝ :=
  weigh U (sends S) + weigh U (sends Sᶜ) - 4

def triError (k : ℕ) (q : V → ℕ) (D : V → V → ℕ) (a b c : V) : ℝ :=
  ((armError k q D a b : ℝ) + armError k q D a c + armError k q D b c) / 2

variable {U : V → V → V → ℝ} {f g : V → V → V → ℝ} {A : Finset V}

omit [DecidableEq V] in
theorem weigh_le_distinct (hu : TripleWeights U)
    (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a b c ≤ g a b c) :
    weigh U f ≤ weigh U g := by
  change payment U f / 2 ≤ payment U g / 2
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  by_cases hab : a = b
  · subst b
    rw [hu.arms a a c,hu.centers a c a,hu.diag]
    simp
  by_cases hac : a = c
  · subst c
    rw [hu.centers a b a,hu.diag]
    simp
  by_cases hbc : b = c
  · subst c
    simp [hu.diag]
  exact mul_le_mul_of_nonneg_right (h a b c hab hac hbc) (hu.nonneg _ _ _)

omit [DecidableEq V] in
theorem weigh_le (hu : TripleWeights U) (h : ∀ a b c, f a b c ≤ g a b c) :
    weigh U f ≤ weigh U g :=
  weigh_le_distinct hu fun a b c _ _ _ => h a b c

omit [DecidableEq V] in
theorem weigh_perimeter (hu : TripleWeights U) (d : V → V → ℝ) :
    weigh U (fun a b c => d a b + d a c + d b c) = 3 * objective d (used U) := by
  change (∑ a, ∑ b, ∑ c, (d a b + d a c + d b c) * U a b c) / 2 = _
  rw [hu.triangle_payment]
  ring

theorem weigh_hits (hu : TripleWeights U) (A : Finset V) :
    weigh U (fun a b c => (hits A a b c : ℝ)) = 3 * (A.card : ℝ) := by
  let h := fun a => if a ∈ A then 1 else 0
  have hh : (∑ a, (h a : ℝ)) = A.card := by
    simp [h]
  have he : (fun a b c => ((h a + h b : ℕ) : ℝ) + ((h a + h c : ℕ) : ℝ) +
      ((h b + h c : ℕ) : ℝ)) = (2:ℝ) • (fun a b c => (hits A a b c : ℝ)) := by
    funext a b c
    simp only [Pi.smul_apply,smul_eq_mul]
    change _ = 2 * ((h a + h b + h c : ℕ) : ℝ)
    push_cast
    ring
  have hw := weigh_perimeter hu (fun a b => ((h a + h b : ℕ) : ℝ))
  rw [he, map_smul, smul_eq_mul, objective_ends hu.feasible, hh] at hw
  linarith

theorem weigh_contained_eq (U : V → V → V → ℝ) (A : Finset V) :
    weigh U (contained A) = tripleMass U A / 2 := by
  have he : contained A = fun a b c => if a ∈ A ∧ b ∈ A ∧ c ∈ A then (1:ℝ) else 0 := by
    funext a b c
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
      simp [contained,hits,ha,hb,hc]
  have hp : payment U (contained A) = tripleMass U A := by
    rw [he]
    simp only [tripleMass,payment,ite_mul,one_mul,zero_mul,ite_and,sum_ite_irrel,
      sum_const_zero,sum_ite_mem,univ_inter]
  exact congrArg (· / 2) hp

theorem weigh_contained (hu : TripleWeights U) {A : Finset V} (ha : large A) :
    weigh U (contained A) ≤ (A.card : ℝ) - 2 := by
  rw [weigh_contained_eq]
  linarith [hu.sparse A ha.1 ha.proper.2]

theorem hits_mass (hu : TripleWeights U) (A : Finset V) :
    3 * (A.card : ℝ) = 3 * weigh U (contained A) + 2 * weigh U (sends Aᶜ) +
      weigh U (sends A) := by
  have he : (fun a b c => (hits A a b c : ℝ)) =
      (3:ℝ) • contained A + (2:ℝ) • sends Aᶜ + sends A := by
    funext a b c
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
      norm_num [contained,sends,hits,ha,hb,hc]
  rw [← weigh_hits hu A,he,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem sends_lower (hu : TripleWeights U) {A : Finset V} (ha : large A) :
    2 ≤ weigh U (sends A) + spare U A := by
  have hc : large Aᶜ := ⟨ha.2, by simpa using ha.1⟩
  have h := hits_mass hu Aᶜ
  rw [compl_compl] at h
  unfold spare
  linarith [weigh_contained hu hc]

theorem spare_nonneg (hu : TripleWeights U) {A : Finset V} (ha : large A) :
    0 ≤ spare U A := by
  have h := sends_lower hu ha
  unfold spare at *
  linarith [hits_mass hu A,weigh_contained hu ha]

theorem sends_upper (hu : TripleWeights U) {A : Finset V} (ha : large A) :
    weigh U (sends A) ≤ 2 + 2 * spare U A := by
  unfold spare
  linarith [hits_mass hu A,weigh_contained hu ha]

theorem spare_cut (hu : TripleWeights U) (A : Finset V) :
    2 * (spare U A + 4) = 3 * cutWeight (used U) A := by
  open CutObjectives in
    have he : (fun a b c => delta A a b + delta A a c + delta A b c) =
        (2:ℝ) • (sends A + sends Aᶜ) := by
      funext a b c
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
        norm_num [sends,hits,delta,ha,hb,hc]
    have h := weigh_perimeter hu (delta A)
    rw [he, map_smul, smul_eq_mul, map_add, objective_delta hu.symmetric] at h
    unfold spare
    linarith

#print axioms spare_cut
#print axioms sends_lower
end
end HalfCuts
