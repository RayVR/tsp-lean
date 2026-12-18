import TriangleMeasure

/-!
# Price of an independent set

A triple pays for its vertices in an independent set with its internal mass
and its three edge prices.
-/

namespace FractionalCuts.TripleWeights
open Finset
open HalfCuts
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

omit [Fintype V] in
private theorem hits_le_contained_add_price
    (f : V → V → ℕ) (hf : ∀ i j, f i j = f j i)
    (I N : Finset V) (hIN : Disjoint I N)
    (hzero : ∀ i ∈ I, ∀ j, i ≠ j → f i j = 0 → j ∈ N)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (HalfCuts.hits I a b c : ℝ) ≤ HalfCuts.contained (I ∪ N) a b c +
      (f a b : ℝ) + f a c + f b c := by
  let h (i : V) : ℕ := if i ∈ I then 1 else 0
  let A := I ∪ N
  have hp (i j : V) (hij : i ≠ j) :
      h i + h j ≤ f i j + if i ∈ A ∧ j ∈ A then 1 else 0 := by
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · have hn := disjoint_left.mp hIN hj
      have : f i j ≠ 0 := fun hz => hn (hzero i hi j hij hz)
      simp [h, A, hi, hj]
      omega
    · by_cases hjN : j ∈ N
      · simp [h, A, hi, hj, hjN]
      have : f i j ≠ 0 := fun hz => hjN (hzero i hi j hij hz)
      simp [h, A, hi, hj, hjN]
      omega
    · by_cases hiN : i ∈ N
      · simp [h, A, hi, hj, hiN]
      have : f i j ≠ 0 := fun hz =>
        hiN (hzero j hj i hij.symm ((hf j i).trans hz))
      simp [h, A, hi, hj, hiN]
      omega
    · simp [h, hi, hj]
  have hh : HalfCuts.hits I a b c ≤ (if HalfCuts.hits A a b c = 3 then 1 else 0) +
      f a b + f a c + f b c := by
    have h1 := hp a b hab
    have h2 := hp a c hac
    have h3 := hp b c hbc
    change h a + h b + h c ≤ _
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
      simp [HalfCuts.hits, ha, hb, hc] at h1 h2 h3 ⊢ <;> omega
  change _ ≤ contained A a b c + (f a b : ℝ) + f a c + f b c
  unfold contained
  split_ifs at hh ⊢ <;> exact_mod_cast hh

/-- The internal mass and the edge prices bound the size of the independent set. -/
theorem independent_price (hu : TripleWeights U)
    (f : V → V → ℕ) (hf : ∀ i j, f i j = f j i)
    (I N : Finset V) (hIN : Disjoint I N)
    (hzero : ∀ i ∈ I, ∀ j, i ≠ j → f i j = 0 → j ∈ N) :
    3 * (I.card : ℝ) ≤ tripleMass U (I ∪ N) / 2 +
      3 * objective (fun i j => (f i j : ℝ)) (used U) := by
  have hpoint := weigh_le_distinct hu
    (hits_le_contained_add_price f hf I N hIN hzero)
  have he : (fun a b c => contained (I ∪ N) a b c +
      (f a b : ℝ) + f a c + f b c) =
      contained (I ∪ N) + (fun a b c => (f a b : ℝ) + f a c + f b c) := by
    funext a b c
    simp only [Pi.add_apply]
    ring
  rw [weigh_hits hu I, he, map_add, weigh_contained_eq,
    weigh_perimeter hu] at hpoint
  exact hpoint

/-- A proper union of a set and its neighbors gives a bound of six on the set. -/
theorem independent_card_le_six (hu : TripleWeights U)
    (f : V → V → ℕ) (hf : ∀ i j, f i j = f j i)
    (I N : Finset V) (hIN : Disjoint I N)
    (hzero : ∀ i ∈ I, ∀ j, i ≠ j → f i j = 0 → j ∈ N)
    (hprice : objective (fun i j => (f i j : ℝ)) (used U) < 3)
    (hNI : N.card ≤ I.card)
    (hproper : I ∪ N ≠ univ) : I.card ≤ 6 := by
  by_cases hcard : 2 ≤ (I ∪ N).card
  swap
  · have := card_le_card (subset_union_left (s₁ := I) (s₂ := N))
    omega
  have hp := independent_price hu f hf I N hIN hzero
  have hs := hu.sparse (I ∪ N) hcard hproper
  have hc : (I ∪ N).card = I.card + N.card := card_union_of_disjoint hIN
  have hcast : ((I ∪ N).card : ℝ) ≤ 2 * (I.card : ℝ) := by
    rw [hc]
    exact_mod_cast (by omega : I.card + N.card ≤ 2 * I.card)
  have hi : (I.card : ℝ) < 7 := by linarith
  have hi' : I.card < 7 := by exact_mod_cast hi
  omega

omit [DecidableEq V] in
private theorem tripleMass_univ (hu : TripleWeights U) :
    tripleMass U (univ : Finset V) = 2 * (Fintype.card V : ℝ) := by
  rw [show tripleMass U (univ : Finset V) = payment U (fun _ _ _ => 1) by
    simp [tripleMass, payment]]
  exact HalfCuts.payment_one hu

/-- If the union includes all vertices, the graph has at most sixteen vertices. -/
theorem card_le_sixteen_of_independent_cover (hu : TripleWeights U)
    (f : V → V → ℕ) (hf : ∀ i j, f i j = f j i)
    (I N : Finset V) (hIN : Disjoint I N)
    (hzero : ∀ i ∈ I, ∀ j, i ≠ j → f i j = 0 → j ∈ N)
    (hprice : objective (fun i j => (f i j : ℝ)) (used U) < 3)
    (hNI : N.card ≤ I.card) (hcover : I ∪ N = univ) :
    Fintype.card V ≤ 16 := by
  have hp := independent_price hu f hf I N hIN hzero
  rw [hcover, tripleMass_univ hu] at hp
  have hc : (I ∪ N).card = I.card + N.card := card_union_of_disjoint hIN
  have hn : Fintype.card V = I.card + N.card := by
    rw [← hc, hcover, card_univ]
  have hnle : (Fintype.card V : ℝ) ≤ 2 * (I.card : ℝ) := by
    rw [hn]
    exact_mod_cast (by omega : I.card + N.card ≤ 2 * I.card)
  have hi : (I.card : ℝ) < 9 := by linarith
  have hiNat : I.card < 9 := by exact_mod_cast hi
  have hi' : I.card ≤ 8 := by omega
  omega

#print axioms independent_price
#print axioms independent_card_le_six
#print axioms card_le_sixteen_of_independent_cover
end
end FractionalCuts.TripleWeights
