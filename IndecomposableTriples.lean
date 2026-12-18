import TripleCounts
import Mathlib.Order.WellFoundedSet

/-!
# Indecomposable integer systems

Record the scale, all multiplicities and all subset slacks.
Subtraction of a smaller feasible record gives a feasible system.
Thus the set of indecomposable systems is a finite antichain for each fixed vertex set.
-/

namespace FractionalCuts
open Finset TourCertificate TSPRealTours
noncomputable section

variable {V : Type} [Fintype V]

/-- An integer system that cannot split into two feasible positive scales. -/
def IndecomposableTriples (q : ℕ) (m : V → V → V → ℕ) : Prop :=
  TripleCounts q m ∧ ¬ ∃ p r : ℕ, ∃ a b : V → V → V → ℕ,
    TripleCounts p a ∧ TripleCounts r b ∧ q = p + r ∧ m = a + b

private def countSlack (q : ℕ) (m : V → V → V → ℕ) (S : Finset V) : ℕ :=
  6 * q * (S.card - 2) - ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, m i j l

private theorem counts_sub {p q : ℕ} {a m : V → V → V → ℕ}
    (ha : TripleCounts p a) (hm : TripleCounts q m) (hp : p < q)
    (hle : a ≤ m) (hs : countSlack p a ≤ countSlack q m) :
    TripleCounts (q - p) (m - a) := by
  have ht (i j l) : (m - a) i j l + a i j l = m i j l :=
    Nat.sub_add_cancel (hle i j l)
  refine ⟨by omega,?_,?_,?_,?_,?_⟩
  · intro i j l
    simp only [Pi.sub_apply,ha.arms i j l,hm.arms i j l]
  · intro i j l
    simp only [Pi.sub_apply,ha.centers i j l,hm.centers i j l]
  · intro i j
    simp [hm.diag]
  · intro i
    have h : (∑ j, ∑ l, (m - a) i j l) + 6*p = 6*q := by
      rw [← ha.degree i,← hm.degree i]
      simp only [← sum_add_distrib,ht]
    omega
  intro S hS hne
  have h := hs S
  unfold countSlack at h
  have h2 := hm.sparse S hS hne
  have h3 : (∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (m - a) i j l) +
      (∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, a i j l) = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, m i j l := by
    simp only [← sum_add_distrib,ht]
  rw [Nat.mul_sub_left_distrib 6 q p,Nat.mul_sub_right_distrib]
  apply Nat.le_sub_of_add_le
  have h4 := Nat.sub_le_iff_le_add.mp h
  have h5 := Nat.add_le_add_left h4 (∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (m - a) i j l)
  rw [← Nat.add_assoc, Nat.add_right_comm, h3, Nat.add_sub_of_le h2] at h5
  exact h5

/-- For a fixed vertex set, only finitely many systems resist addition. -/
theorem finite_indecomposable_triples :
    {z : ℕ × (V → V → V → ℕ) | IndecomposableTriples z.1 z.2}.Finite := by
  let f := fun z : ℕ × (V → V → V → ℕ) =>
    (z.1,(fun t : V × V × V => z.2 t.1 t.2.1 t.2.2),countSlack z.1 z.2)
  let A := {z : ℕ × (V → V → V → ℕ) | IndecomposableTriples z.1 z.2}
  have hinj : Function.Injective f := by
    intro x y h
    refine Prod.ext ?_ ?_
    · have h₁ := congrArg Prod.fst h
      exact h₁
    funext i j l
    exact congrFun (congrArg (fun z => z.2.1) h) (i,j,l)
  have ha : IsAntichain (· ≤ ·) (f '' A) := by
    rintro _ ⟨⟨p,a⟩,ha,rfl⟩ _ ⟨⟨q,m⟩,hm,rfl⟩ hne hle
    change IndecomposableTriples p a at ha
    change IndecomposableTriples q m at hm
    have h (i j l : V) : a i j l ≤ m i j l := hle.2.1 (i,j,l)
    have hp : p ≤ q := hle.1
    rcases hp.eq_or_lt with rfl | hp
    · have he : a = m := by
        funext i j l
        have hh := (ha.1.degree i).trans (hm.1.degree i).symm
        have hr := (sum_eq_sum_iff_of_le (s := univ)
          (fun j _ => sum_le_sum (s := univ) (fun l _ => h i j l))).mp hh
        exact (sum_eq_sum_iff_of_le (fun l _ => h i j l)).mp
          (hr j (mem_univ j)) l (mem_univ l)
      subst m
      exact hne rfl
    exact hm.2 ⟨q-p,p,m-a,a,counts_sub ha.1 hm.1 hp h hle.2.2,ha.1,
      (Nat.sub_add_cancel hp.le).symm,by funext i j l; exact (Nat.sub_add_cancel (h i j l)).symm⟩
  have h1 := Set.IsPWO.of_linearOrder (Set.univ : Set ℕ)
  have h2 := Pi.isPWO (Set.univ : Set (V × V × V → ℕ))
  have h3 := Pi.isPWO (Set.univ : Set (Finset V → ℕ))
  have h4 := h1.prod (h2.prod h3)
  rw [Set.univ_prod_univ,Set.univ_prod_univ] at h4
  exact Set.Finite.of_finite_image
    (ha.finite_of_partiallyWellOrderedOn (h4.mono (Set.subset_univ _))) hinj.injOn

variable [DecidableEq V] {r : V}

/-- Concatenation preserves the required multiplicities. -/
theorem Packed.add {p q : ℕ} {a m : V → V → V → ℕ}
    (ha : Packed r p a) (hm : Packed r q m) : Packed r (p+q) (a+m) := by
  obtain ⟨t,ht,ha⟩ := ha
  obtain ⟨u,hu,hm⟩ := hm
  unfold Packed
  rw [Nat.mul_add]
  refine ⟨Fin.append t u,?_,?_⟩
  · intro s
    refine Fin.addCases ?_ ?_ s
    · intro i
      rw [Fin.append_left]
      exact ht i
    intro i
    rw [Fin.append_right]
    exact hu i
  intro i j
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,ha,hm,Pi.add_apply,sum_add_distrib]

theorem Packed.multiply {q : ℕ} {m : V → V → V → ℕ}
    (h : Packed r q m) (d : ℕ) : Packed r (d*q) (fun i j l => d * m i j l) := by
  induction d with
  | zero =>
    simp only [zero_mul]
    exact ⟨fun s => Fin.elim0 s,fun s => Fin.elim0 s,fun i j => by simp⟩
  | succ d ih =>
    simpa [Nat.succ_mul,Pi.add_def] using ih.add h

/-- At each fixed multiplier, the finite antichain suffices. -/
theorem pack_indecomposables (r : V) (t : ℕ)
    (h : ∀ (q : ℕ) (m : V → V → V → ℕ), IndecomposableTriples q m →
      Packed r (t*q) (fun i j l => t * m i j l)) :
    ∀ (q : ℕ) (m : V → V → V → ℕ), TripleCounts q m →
      Packed r (t*q) (fun i j l => t * m i j l) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro m hm
    by_cases h0 : IndecomposableTriples q m
    · exact h q m h0
    obtain ⟨a,b,x,y,hx,hy,rfl,rfl⟩ := not_not.mp (fun h1 => h0 ⟨hm,h1⟩)
    have ha := ih a (Nat.lt_add_of_pos_right hy.positive) x hx
    have hb := ih b (Nat.lt_add_of_pos_left hx.positive) y hy
    simpa [mul_add,Pi.add_def] using ha.add hb

/-- The exact packing assertion is equivalent to its restriction to
the finite set of indecomposable systems. -/
theorem triplePacking_iff_indecomposable (r : V) :
    TriplePacking r ↔ ∀ q m, IndecomposableTriples q m → Packed r q m := by
  constructor
  · exact fun h q m hm => h q m hm.1
  intro h q m hm
  simpa using pack_indecomposables r 1 (fun p a ha => by simpa using h p a ha) q m hm

#print axioms finite_indecomposable_triples
#print axioms triplePacking_iff_indecomposable
end
end FractionalCuts
