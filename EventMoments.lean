import Localizing
import MatchingFactorial
import Mathlib.Data.Fintype.Sigma

/-!
Square-free Boolean substitution for moment functionals.

Each event variable `f : F` is the sum of literals `e ∈ φ f`.
With `hconf`, each count operator `countOp (φ f)` is idempotent on `m`.
The event moment functional `eventMoment φ m : Finset F → ℝ` keeps `Localizing.PSD d`.
It also gives quadratic and linear reductions that keep the degree bound `d`.
-/

namespace EventMoments

open Finset
open MatchingFactorial

noncomputable section

section Base

variable {E F : Type} [DecidableEq E]

/-- Two count operators commute on moment functionals. -/
theorem countOp_comm (A B : Finset E) :
    Commute (countOp A) (countOp B) := by
  apply LinearMap.ext
  intro m
  funext P
  simp only [Module.End.mul_apply, countOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.insert_comm]

/-- The product of count operators on a finite set `S : Finset F`. -/
def prodOp (φ : F → Finset E) (S : Finset F) : Module.End ℝ (Finset E → ℝ) :=
  S.noncommProd (fun f => countOp (φ f)) (fun _ _ _ _ _ => countOp_comm _ _)

/-- The product operator on the empty set is the identity map. -/
theorem prodOp_empty (φ : F → Finset E) : prodOp φ ∅ = 1 :=
  Finset.noncommProd_empty _ _

/-- With `hconf`, each count operator `countOp (φ f)` is idempotent on `m`. -/
theorem countOp_idem_of_conflict
    {φ : F → Finset E} {m : Finset E → ℝ}
    (hconf : ∀ f, ∀ x ∈ φ f, ∀ z ∈ φ f, x ≠ z → ∀ P, m (insert x (insert z P)) = 0)
    (f : F) :
    countOp (φ f) (countOp (φ f) m) = countOp (φ f) m := by
  funext P
  simp only [countOp, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_eq_single x]
  · rw [Finset.insert_idem]
  · intro z hz hzx
    exact hconf f z hz x hx hzx P
  · intro hx'
    exact absurd hx hx'

/-- The event moment functional `prodOp φ S m ∅`. -/
def eventMoment (φ : F → Finset E) (m : Finset E → ℝ) (S : Finset F) : ℝ :=
  prodOp φ S m ∅

/-- The event moment of the empty set is equal to `m ∅`. -/
theorem eventMoment_empty (φ : F → Finset E) (m : Finset E → ℝ) :
    eventMoment φ m ∅ = m ∅ := by
  simp [eventMoment, prodOp_empty]

end Base

section Reductions

variable {E F : Type} [DecidableEq E] [DecidableEq F]

/-- If `f ∉ S`, `prodOp φ (insert f S)` is equal to `countOp (φ f) * prodOp φ S`. -/
theorem prodOp_insert_of_not_mem (φ : F → Finset E) {f : F} {S : Finset F} (hf : f ∉ S) :
    prodOp φ (insert f S) = countOp (φ f) * prodOp φ S :=
  Finset.noncommProd_insert_of_not_mem _ _ _ _ hf

/-- Each count operator commutes with each product operator. -/
theorem prodOp_comm_countOp (φ : F → Finset E) (A : Finset E) (S : Finset F) :
    Commute (countOp A) (prodOp φ S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prodOp_empty]
    exact Commute.one_right _
  | @insert f S hf ih =>
    rw [prodOp_insert_of_not_mem φ hf]
    exact (countOp_comm A (φ f)).mul_right ih

/-- If `hconf` holds and `f ∈ S`, `countOp (φ f)` does not change `prodOp φ S m`. -/
theorem countOp_prodOp_of_mem
    {φ : F → Finset E} {m : Finset E → ℝ}
    (hconf : ∀ f, ∀ x ∈ φ f, ∀ z ∈ φ f, x ≠ z → ∀ P, m (insert x (insert z P)) = 0)
    {f : F} {S : Finset F} (hf : f ∈ S) :
    countOp (φ f) (prodOp φ S m) = prodOp φ S m := by
  have hnot : f ∉ S.erase f := Finset.not_mem_erase f S
  have hcomm : countOp (φ f) * prodOp φ (S.erase f) =
      prodOp φ (S.erase f) * countOp (φ f) :=
    prodOp_comm_countOp φ (φ f) (S.erase f)
  have hcomm_apply : ∀ n : Finset E → ℝ,
      countOp (φ f) (prodOp φ (S.erase f) n) = prodOp φ (S.erase f) (countOp (φ f) n) := by
    intro n
    exact congrArg (fun op => op n) hcomm
  rw [← Finset.insert_erase hf, prodOp_insert_of_not_mem φ hnot, Module.End.mul_apply]
  rw [hcomm_apply, hcomm_apply, countOp_idem_of_conflict hconf f, ← hcomm_apply]

/-- With `hconf`, `prodOp φ (insert f S) m` is equal to `countOp (φ f) (prodOp φ S m)`. -/
theorem prodOp_insert
    {φ : F → Finset E} {m : Finset E → ℝ}
    (hconf : ∀ f, ∀ x ∈ φ f, ∀ z ∈ φ f, x ≠ z → ∀ P, m (insert x (insert z P)) = 0)
    (f : F) (S : Finset F) :
    prodOp φ (insert f S) m = countOp (φ f) (prodOp φ S m) := by
  by_cases hf : f ∈ S
  · rw [Finset.insert_eq_of_mem hf]
    exact (countOp_prodOp_of_mem hconf hf).symm
  · rw [prodOp_insert_of_not_mem φ hf, Module.End.mul_apply]

/-- With `hconf`, `prodOp φ (S ∪ T) m` is equal to `prodOp φ S (prodOp φ T m)`. -/
theorem prodOp_union
    {φ : F → Finset E} {m : Finset E → ℝ}
    (hconf : ∀ f, ∀ x ∈ φ f, ∀ z ∈ φ f, x ≠ z → ∀ P, m (insert x (insert z P)) = 0)
    (S T : Finset F) :
    prodOp φ (S ∪ T) m = prodOp φ S (prodOp φ T m) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [prodOp_empty]
  | @insert f S hf ih =>
    rw [Finset.insert_union, prodOp_insert hconf f (S ∪ T), ih,
      prodOp_insert_of_not_mem φ hf, Module.End.mul_apply]

/-- Each product operator `prodOp φ S` is a finite sum of set shifts with a maximum size of `S.card`. -/
theorem prodOp_expand (φ : F → Finset E) (S : Finset F) :
    ∃ (I : Type) (_ : Fintype I) (B : I → Finset E),
      (∀ α, (B α).card ≤ S.card) ∧
      ∀ (n : Finset E → ℝ) (P : Finset E),
        prodOp φ S n P = ∑ α : I, n (B α ∪ P) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, fun _ => ∅, fun _ => by simp, fun n P => ?_⟩
    simp [prodOp_empty]
  | @insert f S hf ih =>
    obtain ⟨I, instI, B, hcard, hexp⟩ := ih
    refine ⟨{e : E // e ∈ φ f} × I, inferInstance, fun p => insert p.1.1 (B p.2), ?_, ?_⟩
    · rintro ⟨e, α⟩
      rw [Finset.card_insert_of_not_mem hf]
      exact (Finset.card_insert_le e.1 (B α)).trans (Nat.add_le_add_right (hcard α) 1)
    · intro n P
      rw [prodOp_insert_of_not_mem φ hf, Module.End.mul_apply]
      change ∑ e ∈ φ f, prodOp φ S n (insert e P) = _
      rw [← Finset.sum_coe_sort (φ f) (fun e => prodOp φ S n (insert e P)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hexp n (insert e.1 P)]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.union_insert, Finset.insert_union]

/-- With `hconf`, `eventMoment φ m (insert f S)` is the sum of `prodOp φ S m {e}` for `e ∈ φ f`. -/
theorem eventMoment_insert
    {φ : F → Finset E} {m : Finset E → ℝ}
    (hconf : ∀ f, ∀ x ∈ φ f, ∀ z ∈ φ f, x ≠ z → ∀ P, m (insert x (insert z P)) = 0)
    (f : F) (S : Finset F) :
    eventMoment φ m (insert f S) = ∑ e ∈ φ f, prodOp φ S m {e} := by
  rw [eventMoment, prodOp_insert hconf f S]
  simp [countOp]

/-- With `hconf`, one finite family gives the quadratic sum and each one-variable shift. -/
theorem quadratic_reduction
    (φ : F → Finset E) (m : Finset E → ℝ)
    (hconf : ∀ f, ∀ x ∈ φ f, ∀ z ∈ φ f, x ≠ z → ∀ P, m (insert x (insert z P)) = 0)
    (d : ℕ) (T : Type) [Fintype T] (S : T → Finset F) (y : T → ℝ)
    (hS : ∀ i, (S i).card ≤ d) :
    ∃ (R : Type) (_ : Fintype R) (A : R → Finset E) (z : R → ℝ),
      (∀ i, (A i).card ≤ d) ∧
      (∑ i : T, ∑ j : T, y i * y j * eventMoment φ m (S i ∪ S j)) =
        ∑ i : R, ∑ j : R, z i * z j * m (A i ∪ A j) ∧
      ∀ f : F,
        (∑ i : T, ∑ j : T, y i * y j * eventMoment φ m (insert f (S i ∪ S j))) =
          ∑ e ∈ φ f, ∑ i : R, ∑ j : R, z i * z j * m (insert e (A i ∪ A j)) := by
  choose I instI B hB hexp using fun i : T => prodOp_expand φ (S i)
  letI : ∀ i : T, Fintype (I i) := instI
  have hquad : ∀ P : Finset E,
      (∑ i : T, ∑ j : T, y i * y j * prodOp φ (S i ∪ S j) m P) =
        ∑ p : Σ i : T, I i, ∑ q : Σ j : T, I j,
          y p.1 * y q.1 * m ((B p.1 p.2 ∪ B q.1 q.2) ∪ P) := by
    intro P
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      ∑ j : T, y i * y j * prodOp φ (S i ∪ S j) m P
          = ∑ j : T, ∑ α : I i, ∑ β : I j,
              y i * y j * m ((B i α ∪ B j β) ∪ P) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [prodOp_union hconf (S i) (S j), hexp i (prodOp φ (S j) m) P, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [hexp j m (B i α ∪ P), Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [← Finset.union_assoc, Finset.union_comm (B j β) (B i α)]
      _ = ∑ α : I i, ∑ j : T, ∑ β : I j,
            y i * y j * m ((B i α ∪ B j β) ∪ P) := Finset.sum_comm
      _ = ∑ α : I i, ∑ q : Σ j : T, I j,
            y i * y q.1 * m ((B i α ∪ B q.1 q.2) ∪ P) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Fintype.sum_sigma]
  refine ⟨Σ i : T, I i, inferInstance, fun p => B p.1 p.2, fun p => y p.1, ?_, ?_, ?_⟩
  · rintro ⟨i, α⟩
    exact (hB i α).trans (hS i)
  · simpa only [eventMoment, Finset.union_empty] using hquad ∅
  · intro f
    calc
      ∑ i : T, ∑ j : T, y i * y j * eventMoment φ m (insert f (S i ∪ S j))
          = ∑ i : T, ∑ j : T, ∑ e ∈ φ f,
              y i * y j * prodOp φ (S i ∪ S j) m {e} := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [eventMoment_insert hconf, Finset.mul_sum]
      _ = ∑ i : T, ∑ e ∈ φ f, ∑ j : T,
            y i * y j * prodOp φ (S i ∪ S j) m {e} := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ e ∈ φ f, ∑ i : T, ∑ j : T,
            y i * y j * prodOp φ (S i ∪ S j) m {e} := Finset.sum_comm
      _ = ∑ e ∈ φ f, ∑ p : Σ i : T, I i, ∑ q : Σ j : T, I j,
            y p.1 * y q.1 * m (insert e (B p.1 p.2 ∪ B q.1 q.2)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          simpa only [Finset.insert_eq, Finset.union_comm {e}] using hquad {e}

/-- If `hconf` holds and `m` is `Localizing.PSD d`, `eventMoment φ m` is `Localizing.PSD d`. -/
theorem psd_eventMoment
    (φ : F → Finset E) (m : Finset E → ℝ)
    (hconf : ∀ f, ∀ x ∈ φ f, ∀ z ∈ φ f, x ≠ z → ∀ P, m (insert x (insert z P)) = 0)
    (d : ℕ) (hm : Localizing.PSD d m) :
    Localizing.PSD d (eventMoment φ m) := by
  intro T _ S y hS
  obtain ⟨R, _, A, z, hA, hEq, _⟩ := quadratic_reduction φ m hconf d T S y hS
  rw [hEq]
  exact hm R A z hA

/-- With `hconf`, one finite family gives `eventMoment φ m U` and each one-variable shift. -/
theorem linear_reduction
    (φ : F → Finset E) (m : Finset E → ℝ)
    (hconf : ∀ f, ∀ x ∈ φ f, ∀ z ∈ φ f, x ≠ z → ∀ P, m (insert x (insert z P)) = 0)
    (d : ℕ) (U : Finset F) (hU : U.card ≤ d) :
    ∃ (R : Type) (_ : Fintype R) (A : R → Finset E) (z : R → ℝ),
      (∀ i, (A i).card ≤ d) ∧
      eventMoment φ m U = ∑ i : R, z i * m (A i) ∧
      ∀ f : F,
        eventMoment φ m (insert f U) = ∑ e ∈ φ f, ∑ i : R, z i * m (insert e (A i)) := by
  obtain ⟨I, instI, B, hcard, hexp⟩ := prodOp_expand φ U
  refine ⟨I, instI, B, fun _ => 1, fun i => (hcard i).trans hU, ?_, ?_⟩
  · simpa only [eventMoment, one_mul, Finset.union_empty] using hexp m ∅
  · intro f
    rw [eventMoment_insert hconf]
    refine Finset.sum_congr rfl fun e _ => ?_
    simpa only [one_mul, Finset.insert_eq, Finset.union_comm {e}] using hexp m {e}

end Reductions

#print axioms eventMoment_empty
#print axioms psd_eventMoment
#print axioms quadratic_reduction
#print axioms linear_reduction

end

end EventMoments
