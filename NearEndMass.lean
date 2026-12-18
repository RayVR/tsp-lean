import TriangleMeasure
import TriangleLeg

/-!
# Triple mass near one end of a cut

Count the triples with two or three vertices in a large shore.
Their mass plus the split slack bounds the shore cardinality.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

/-- Majority triples and the crossing allowance cover the shore cardinality. -/
theorem near_end_mass (hu : TripleWeights U) {A : Finset V} (ha : large A) :
    (A.card : ℝ) ≤
      weigh U (fun a b c ↦ if 2 ≤ hits A a b c then (1 : ℝ) else 0) +
        spare U A := by
  let P : V → V → V → ℝ := fun a b c ↦
    if 2 ≤ hits A a b c then 1 else 0
  have hP : P = contained A + sends Aᶜ := by
    funext a b c
    by_cases ha' : a ∈ A <;> by_cases hb' : b ∈ A <;> by_cases hc' : c ∈ A <;>
      norm_num [P, contained, sends, hits, ha', hb', hc']
  have hmass := hits_mass hu A
  have hinterior := weigh_contained hu ha
  change (A.card : ℝ) ≤ weigh U P + spare U A
  rw [hP, map_add]
  unfold spare
  linarith

/-- A large shore requires two or more units of majority mass and slack. -/
theorem near_end_mass_two (hu : TripleWeights U) {A : Finset V} (ha : large A) :
    2 ≤ weigh U (fun a b c ↦ if 2 ≤ hits A a b c then (1 : ℝ) else 0) +
      spare U A := by
  exact (show (2 : ℝ) ≤ A.card by exact_mod_cast ha.1).trans (near_end_mass hu ha)

omit [Fintype V] in
private theorem residue_pair_error {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    2 * (residue k (q a) + residue k (q b)) ≤
      2 * lengthSum L a b +
        2 * (armError k q (lengthSum L) a b +
          armError k q (lengthSum L) a c + armError k q (lengthSum L) b c) := by
  have hs (i j : V) : lengthSum L i j = lengthSum L j i := length_symm L i j
  have hz (i : V) : lengthSum L i i = 0 := by simp [lengthSum, across]
  have ht (i j l : V) : lengthSum L i l ≤ lengthSum L i j + lengthSum L j l :=
    lengthSum_triangle L i j l
  have ha := arm_residue hk q (lengthSum L) hs hz ht
    (fun i j _ ↦ he i j) hab hac hbc
  have hb := arm_residue hk q (lengthSum L) hs hz ht
    (fun i j _ ↦ he i j) (Ne.symm hab) hbc hac
  rw [error_symm hs b a, hs b a] at hb
  omega

omit [Fintype V] in
private theorem residue_pair_real {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (d h : ℕ) (hd : ∀ i, d ≤ residue k (q i))
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdiam : lengthSum L a b ≤ 2 * h) :
    (d : ℝ) ≤ h + triError k q (lengthSum L) a b c := by
  have hp := residue_pair_error hk q L he hab hac hbc
  have hnat :
      2 * d ≤ 2 * h + armError k q (lengthSum L) a b +
        armError k q (lengthSum L) a c + armError k q (lengthSum L) b c := by
    have ha := hd a
    have hb := hd b
    omega
  have hreal : ((2 * d : ℕ) : ℝ) ≤
      ((2 * h + armError k q (lengthSum L) a b +
        armError k q (lengthSum L) a c + armError k q (lengthSum L) b c : ℕ) : ℝ) := by
    exact_mod_cast hnat
  norm_num [Nat.cast_add, Nat.cast_mul] at hreal
  unfold triError
  linarith

omit [Fintype V] in
/-- Two labels in a bounded-diameter set pay one residue through triangle error. -/
theorem near_end_residue_error {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (d h : ℕ) (hd : ∀ i, d ≤ residue k (q i))
    {A : Finset V}
    (hdiam : ∀ i ∈ A, ∀ j ∈ A, lengthSum L i j ≤ 2 * h)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hhits : 2 ≤ hits A a b c) :
    (d : ℝ) ≤ h + triError k q (lengthSum L) a b c := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A
  · exact residue_pair_real hk q L he d h hd hab hac hbc (hdiam a ha b hb)
  · exact residue_pair_real hk q L he d h hd hab hac hbc (hdiam a ha b hb)
  · have hp := residue_pair_real hk q L he d h hd hac hab (Ne.symm hbc)
      (hdiam a ha c hc)
    have ht : triError k q (lengthSum L) a c b =
        triError k q (lengthSum L) a b c := by
      unfold triError
      rw [error_symm (length_symm L) c b]
      ring
    rw [ht] at hp
    exact hp
  · simp [hits, ha, hb, hc] at hhits
  · have hp := residue_pair_real hk q L he d h hd hbc (Ne.symm hab) (Ne.symm hac)
      (hdiam b hb c hc)
    have ht : triError k q (lengthSum L) b c a =
        triError k q (lengthSum L) a b c := by
      unfold triError
      rw [error_symm (length_symm L) b a, error_symm (length_symm L) c a]
      ring
    rw [ht] at hp
    exact hp
  · simp [hits, ha, hb, hc] at hhits
  · simp [hits, ha, hb, hc] at hhits
  · simp [hits, ha, hb, hc] at hhits

omit [Fintype V] in
/-- A global diameter bound gives the residue-error estimate on each distinct triple. -/
theorem global_residue_error {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (d h : ℕ) (hd : ∀ i, d ≤ residue k (q i))
    (hdiam : ∀ i j, lengthSum L i j ≤ 2 * h)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (d : ℝ) ≤ h + triError k q (lengthSum L) a b c :=
  residue_pair_real hk q L he d h hd hab hac hbc (hdiam a b)

#print axioms near_end_mass
#print axioms near_end_mass_two
#print axioms near_end_residue_error
#print axioms global_residue_error

end
end HalfCuts
