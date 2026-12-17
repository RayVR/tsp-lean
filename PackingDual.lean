import EqualityOrbit
import PackingSquares

/-!
Equality-orbit costs and square packing bounds give one nonnegative remaining-cost certificate.
-/

open scoped BigOperators Matrix

namespace PackingDual

open Finset

variable {R E I : Type*} [Fintype R] [Fintype E] [Fintype I] [DecidableEq E]

/-- Sum the coordinates in one packing family. -/
def packingValue (x : E → ℝ) (F : Finset E) : ℝ := ∑ e ∈ F, x e

/-- Add the prices of all packing families to an equality-orbit cost. -/
def residual (A : Matrix R E ℝ) (c : E → ℝ) (y : R → ℝ)
    (F : I → Finset E) (price : I → ℝ) (e : E) : ℝ :=
  EqualityOrbit.reweight A c y e + ∑ i : I, price i * if e ∈ F i then 1 else 0

/-- The equality and packing prices give the certified objective bound. -/
def certificateBound (b : R → ℝ) (y : R → ℝ) (k : I → ℕ) (price : I → ℝ) : ℝ :=
  -(y ⬝ᵥ b) - ∑ i : I, price i * (k i : ℝ)

private theorem residual_dot (A : Matrix R E ℝ) (c : E → ℝ) (y : R → ℝ)
    (F : I → Finset E) (price : I → ℝ) (x : E → ℝ) :
    residual A c y F price ⬝ᵥ x = EqualityOrbit.reweight A c y ⬝ᵥ x +
      ∑ i : I, price i * packingValue x (F i) := by
  unfold residual dotProduct
  calc
    ∑ e : E, (EqualityOrbit.reweight A c y e +
        ∑ i : I, price i * if e ∈ F i then 1 else 0) * x e =
        (∑ e : E, EqualityOrbit.reweight A c y e * x e) +
          ∑ e : E, (∑ i : I, price i * if e ∈ F i then 1 else 0) * x e := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun e _ => ?_
            ring
    _ = (∑ e : E, EqualityOrbit.reweight A c y e * x e) +
        ∑ e : E, ∑ i : I, (price i * if e ∈ F i then 1 else 0) * x e := by
            congr 1
            refine sum_congr rfl fun e _ => ?_
            rw [sum_mul]
    _ = (∑ e : E, EqualityOrbit.reweight A c y e * x e) +
        ∑ i : I, ∑ e : E, (price i * if e ∈ F i then 1 else 0) * x e := by
            congr 1
            exact sum_comm
    _ = (∑ e : E, EqualityOrbit.reweight A c y e * x e) +
        ∑ i : I, price i * packingValue x (F i) := by
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [packingValue,Finset.mul_sum]
      simp

/-- The identity divides the equality value and the remaining capacity of each family. -/
theorem identity (A : Matrix R E ℝ) (b : R → ℝ) (c : E → ℝ) (y : R → ℝ)
    (F : I → Finset E) (k : I → ℕ) (price : I → ℝ) (x : E → ℝ)
    (hx : A *ᵥ x = b) :
    c ⬝ᵥ x + y ⬝ᵥ b + ∑ i : I, price i * (k i : ℝ) =
      residual A c y F price ⬝ᵥ x +
        ∑ i : I, price i * ((k i : ℝ) - packingValue x (F i)) := by
  rw [residual_dot,EqualityOrbit.obj_reweight A b c y x hx]
  have hsum : (∑ i : I, price i * (k i : ℝ)) =
      (∑ i : I, price i * packingValue x (F i)) +
        ∑ i : I, price i * ((k i : ℝ) - packingValue x (F i)) := by
    change (∑ i ∈ (univ : Finset I), _) = _
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  ring

omit [Fintype E] [Fintype I] in
private theorem sos_packing_le {t : ℕ} {m : Finset E → ℝ}
    (h : Localizing.PSD t m) (hnorm : m ∅ = 1)
    (F : I → Finset E) (k : I → ℕ)
    (hk : ∀ i, 1 ≤ k i) (ht : 2 ≤ t) (hdeg : ∀ i, k i + 1 ≤ 2 * t)
    (hconf : ∀ i B, B ∈ (F i).powersetCard (k i + 1) →
      ∃ e ∈ B, ∃ f ∈ B, e ≠ f ∧ m {e,f} = 0) :
    ∀ i, packingValue (fun e => m {e}) (F i) ≤ (k i : ℝ) := by
  intro i
  have hi := MatchingFactorial.independent_count_le h (hk i) ht (hdeg i) (hconf i)
  simpa [packingValue,hnorm] using hi

/-- A normalized square packing certificate gives a lower objective bound. -/
theorem sos_lower_bound {t : ℕ} {m : Finset E → ℝ}
    (h : Localizing.PSD t m) (hnorm : m ∅ = 1)
    (A : Matrix R E ℝ) (b : R → ℝ) (c : E → ℝ) (y : R → ℝ)
    (F : I → Finset E) (k : I → ℕ) (price : I → ℝ)
    (hx : A *ᵥ (fun e => m {e}) = b)
    (hk : ∀ i, 1 ≤ k i) (ht : 2 ≤ t) (hdeg : ∀ i, k i + 1 ≤ 2 * t)
    (hconf : ∀ i B, B ∈ (F i).powersetCard (k i + 1) →
      ∃ e ∈ B, ∃ f ∈ B, e ≠ f ∧ m {e,f} = 0)
    (hprice : ∀ i, 0 ≤ price i) (hr : ∀ e, 0 ≤ residual A c y F price e) :
    certificateBound b y k price ≤ c ⬝ᵥ (fun e => m {e}) := by
  let x : E → ℝ := fun e => m {e}
  have hx0 (e : E) : 0 ≤ x e := Localizing.psd_nonneg h (by simp; omega)
  have hpack := sos_packing_le h hnorm F k hk ht hdeg hconf
  have hr0 : 0 ≤ residual A c y F price ⬝ᵥ x :=
    sum_nonneg fun e _ => mul_nonneg (hr e) (hx0 e)
  have hs0 : 0 ≤ ∑ i : I, price i * ((k i : ℝ) - packingValue x (F i)) :=
    sum_nonneg fun i _ => mul_nonneg (hprice i) (sub_nonneg.mpr (hpack i))
  have hid := identity A b c y F k price x hx
  unfold certificateBound
  linarith

/-- Equality in the limit gives zero variables for positive remaining costs and tight positive-price families. -/
theorem sos_complementarity {t : ℕ} {m : Finset E → ℝ}
    (h : Localizing.PSD t m) (hnorm : m ∅ = 1)
    (A : Matrix R E ℝ) (b : R → ℝ) (c : E → ℝ) (y : R → ℝ)
    (F : I → Finset E) (k : I → ℕ) (price : I → ℝ)
    (hx : A *ᵥ (fun e => m {e}) = b)
    (hk : ∀ i, 1 ≤ k i) (ht : 2 ≤ t) (hdeg : ∀ i, k i + 1 ≤ 2 * t)
    (hconf : ∀ i B, B ∈ (F i).powersetCard (k i + 1) →
      ∃ e ∈ B, ∃ f ∈ B, e ≠ f ∧ m {e,f} = 0)
    (hprice : ∀ i, 0 ≤ price i) (hr : ∀ e, 0 ≤ residual A c y F price e)
    (heq : c ⬝ᵥ (fun e => m {e}) = certificateBound b y k price) :
    (∀ e, 0 < residual A c y F price e → m {e} = 0) ∧
      ∀ i, 0 < price i → packingValue (fun e => m {e}) (F i) = (k i : ℝ) := by
  let x : E → ℝ := fun e => m {e}
  have hx0 (e : E) : 0 ≤ x e := Localizing.psd_nonneg h (by simp; omega)
  have hpack := sos_packing_le h hnorm F k hk ht hdeg hconf
  have hrterms (e : E) : 0 ≤ residual A c y F price e * x e := mul_nonneg (hr e) (hx0 e)
  have hsterms (i : I) : 0 ≤ price i * ((k i : ℝ) - packingValue x (F i)) :=
    mul_nonneg (hprice i) (sub_nonneg.mpr (hpack i))
  have hid := identity A b c y F k price x hx
  have htotal : residual A c y F price ⬝ᵥ x +
      ∑ i : I, price i * ((k i : ℝ) - packingValue x (F i)) = 0 := by
    unfold certificateBound at heq
    dsimp only [x] at hid heq ⊢
    linarith
  have hrzero : residual A c y F price ⬝ᵥ x = 0 := by
    have hs0 : 0 ≤ ∑ i : I, price i * ((k i : ℝ) - packingValue x (F i)) :=
      sum_nonneg fun i _ => hsterms i
    have hr0 : 0 ≤ residual A c y F price ⬝ᵥ x :=
      sum_nonneg fun e _ => hrterms e
    linarith
  have hszero : ∑ i : I, price i * ((k i : ℝ) - packingValue x (F i)) = 0 := by
    linarith
  constructor
  · intro e hre
    have hz := (sum_eq_zero_iff_of_nonneg (fun e _ => hrterms e)).mp hrzero e (mem_univ e)
    exact (mul_eq_zero.mp hz).resolve_left hre.ne'
  · intro i hli
    have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => hsterms i)).mp hszero i (mem_univ i)
    change packingValue x (F i) = (k i : ℝ)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hli.ne')).symm

/-- A remaining cost above the incumbent budget excludes one binary coordinate. -/
theorem exclude_binary_below_incumbent
    (A : Matrix R E ℝ) (b : R → ℝ) (c : E → ℝ) (y : R → ℝ)
    (F : I → Finset E) (k : I → ℕ) (price : I → ℝ) (x : E → ℝ)
    (hx : A *ᵥ x = b) (hx0 : ∀ e, 0 ≤ x e)
    (hpack : ∀ i, packingValue x (F i) ≤ (k i : ℝ))
    (hprice : ∀ i, 0 ≤ price i) (hr : ∀ e, 0 ≤ residual A c y F price e)
    (incumbent : ℝ) (hcost : c ⬝ᵥ x < incumbent) {e : E}
    (hbin : x e = 0 ∨ x e = 1)
    (hbudget : incumbent - certificateBound b y k price ≤ residual A c y F price e) :
    x e = 0 := by
  rcases hbin with hzero|hone
  · exact hzero
  · exfalso
    have hid := identity A b c y F k price x hx
    have hrterm : residual A c y F price e * x e ≤ residual A c y F price ⬝ᵥ x :=
      single_le_sum (fun j _ => mul_nonneg (hr j) (hx0 j)) (mem_univ e)
    have hs0 : 0 ≤ ∑ i : I, price i * ((k i : ℝ) - packingValue x (F i)) :=
      sum_nonneg fun i _ => mul_nonneg (hprice i) (sub_nonneg.mpr (hpack i))
    unfold certificateBound at hbudget
    rw [hone,mul_one] at hrterm
    linarith

#print axioms identity
#print axioms sos_lower_bound
#print axioms sos_complementarity
#print axioms exclude_binary_below_incumbent

end PackingDual
