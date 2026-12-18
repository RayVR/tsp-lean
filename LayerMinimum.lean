import LayerExchange
import ConnectedLayers

/-!
# Minimum-departure permutation realizations

Each integer system has a permutation realization of minimum cost for one cut.
An alternating exchange gives an orbit obstruction for each zero-departure layer.
-/

namespace FractionalCuts

open Finset Equiv.Perm HalfCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- All specified undirected edge counts hold for this family of permutations. -/
def LayerRealization {q : ℕ} (m : V → V → V → ℕ)
    (p : Fin (3 * q) → Equiv.Perm V) : Prop :=
  (∀ s i, p s i ≠ i) ∧
    ∀ i j, (∑ s, ((if p s i = j then 1 else 0) +
      (if p s j = i then 1 else 0))) = ∑ l, m i j l

/-- The sum of squared departures for one cut. -/
def departureSquare {I : Type} [Fintype I]
    (p : I → Equiv.Perm V) (S : Finset V) : ℕ :=
  ∑ s, departureCount (p s) S ^ 2

/-- Each feasible integer system has a realization of minimum cost for one cut. -/
theorem TripleCounts.exists_minimum_layers {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (S : Finset V) :
    ∃ p : Fin (3 * q) → Equiv.Perm V,
      LayerRealization m p ∧
        ∀ p' : Fin (3 * q) → Equiv.Perm V,
          LayerRealization m p' → departureSquare p S ≤ departureSquare p' S := by
  classical
  obtain ⟨p₀, hp₀fixed, hp₀count⟩ := hm.covers
  let F := (univ : Finset (Fin (3 * q) → Equiv.Perm V)).filter
    fun p => LayerRealization m p
  have hp₀F : p₀ ∈ F := mem_filter.mpr ⟨mem_univ _, hp₀fixed, hp₀count⟩
  obtain ⟨p, hpF, hpmin⟩ := exists_min_image F (fun p => departureSquare p S) ⟨p₀, hp₀F⟩
  refine ⟨p, (mem_filter.mp hpF).2, ?_⟩
  intro p' hp'
  exact hpmin p' (mem_filter.mpr ⟨mem_univ _, hp'⟩)

/-- Replace two layers by their alternating exchange. -/
def exchangeLayers {I : Type} [DecidableEq I] (p : I → Equiv.Perm V)
    (a b : I) (A : Finset V) (hA : ExchangeInvariant (p a) (p b) A) :
    I → Equiv.Perm V := fun s =>
  if s = a then exchangeLeft (p a) (p b) A hA
  else if s = b then exchangeRight (p a) (p b) A hA
  else p s

@[simp]
theorem exchangeLayers_left {I : Type} [DecidableEq I] (p : I → Equiv.Perm V)
    (a b : I) (A : Finset V)
    (hA : ExchangeInvariant (p a) (p b) A) :
    exchangeLayers p a b A hA a = exchangeLeft (p a) (p b) A hA := by
  simp [exchangeLayers]

@[simp]
theorem exchangeLayers_right {I : Type} [DecidableEq I] (p : I → Equiv.Perm V)
    (a b : I) (hab : a ≠ b) (A : Finset V)
    (hA : ExchangeInvariant (p a) (p b) A) :
    exchangeLayers p a b A hA b = exchangeRight (p a) (p b) A hA := by
  simp [exchangeLayers, hab, Ne.symm hab]

theorem exchangeLayers_of_ne {I : Type} [DecidableEq I] (p : I → Equiv.Perm V)
    (a b s : I) (hsa : s ≠ a) (hsb : s ≠ b) (A : Finset V)
    (hA : ExchangeInvariant (p a) (p b) A) :
    exchangeLayers p a b A hA s = p s := by
  simp [exchangeLayers, hsa, hsb]

private theorem sum_eq_erase_two_add {I : Type} [Fintype I] [DecidableEq I]
    {M : Type} [AddCommMonoid M] (f : I → M) {a b : I} (hab : a ≠ b) :
    ∑ s, f s = ∑ s ∈ (univ.erase a).erase b, f s + f b + f a := by
  calc
    ∑ s, f s = (∑ s ∈ univ.erase a, f s) + f a :=
      (sum_erase_add univ f (mem_univ a)).symm
    _ = ((∑ s ∈ (univ.erase a).erase b, f s) + f b) + f a := by
      rw [sum_erase_add (univ.erase a) f (by simp [hab, Ne.symm hab])]
    _ = ∑ s ∈ (univ.erase a).erase b, f s + f b + f a := rfl

theorem exchangeLayers_realizes {q : ℕ} {m : V → V → V → ℕ}
    {p : Fin (3 * q) → Equiv.Perm V} (hp : LayerRealization m p)
    {a b : Fin (3 * q)} (hab : a ≠ b) (A : Finset V)
    (hA : ExchangeInvariant (p a) (p b) A) :
    LayerRealization m (exchangeLayers p a b A hA) := by
  constructor
  · intro s i
    by_cases hsa : s = a
    · subst s
      rw [exchangeLayers_left]
      by_cases hi : i ∈ A <;> simp [hi, hp.1]
    by_cases hsb : s = b
    · subst s
      by_cases hi : i ∈ A <;> simp [hab, hi, hp.1]
    rw [exchangeLayers_of_ne p a b s hsa hsb]
    exact hp.1 s i
  intro i j
  let arc := fun P : Equiv.Perm V =>
    (if P i = j then 1 else 0) + (if P j = i then 1 else 0)
  rw [← hp.2 i j]
  rw [sum_eq_erase_two_add (fun s => arc (exchangeLayers p a b A hA s)) hab,
    sum_eq_erase_two_add (fun s => arc (p s)) hab]
  have hout : ∀ s ∈ (univ.erase a).erase b,
      exchangeLayers p a b A hA s = p s := by
    intro s hs
    have hsb : s ≠ b := (mem_erase.mp hs).1
    have hsa : s ≠ a := (mem_erase.mp (mem_erase.mp hs).2).1
    exact exchangeLayers_of_ne p a b s hsa hsb A hA
  rw [sum_congr rfl fun s hs => congrArg arc (hout s hs)]
  simp only [exchangeLayers_left p a b A hA,
    exchangeLayers_right p a b hab A hA]
  have h₁ := exchange_arc_count (p a) (p b) A hA i j
  have h₂ := exchange_arc_count (p a) (p b) A hA j i
  dsimp only [arc]
  omega

theorem pair_minimal_of_global {q : ℕ} {m : V → V → V → ℕ}
    {p : Fin (3 * q) → Equiv.Perm V} {S : Finset V}
    (hp : LayerRealization m p)
    (hmin : ∀ p' : Fin (3 * q) → Equiv.Perm V,
      LayerRealization m p' → departureSquare p S ≤ departureSquare p' S)
    {a b : Fin (3 * q)} (hab : a ≠ b) :
    PairDepartureMinimal (p a) (p b) S := by
  intro A hA
  let p' := exchangeLayers p a b A hA
  have hp' : LayerRealization m p' := exchangeLayers_realizes hp hab A hA
  have h := hmin p' hp'
  unfold departureSquare at h
  rw [sum_eq_erase_two_add (fun s => departureCount (p s) S ^ 2) hab,
    sum_eq_erase_two_add (fun s => departureCount (p' s) S ^ 2) hab] at h
  have hout : ∀ s ∈ (univ.erase a).erase b, p' s = p s := by
    intro s hs
    have hsb : s ≠ b := (mem_erase.mp hs).1
    have hsa : s ≠ a := (mem_erase.mp (mem_erase.mp hs).2).1
    exact exchangeLayers_of_ne p a b s hsa hsb A hA
  rw [sum_congr rfl fun s hs => congrArg (fun P => departureCount P S ^ 2)
    (hout s hs)] at h
  change departureCount (p a) S ^ 2 + departureCount (p b) S ^ 2 ≤
    departureCount (exchangeLeft (p a) (p b) A hA) S ^ 2 +
      departureCount (exchangeRight (p a) (p b) A hA) S ^ 2
  simp only [p', exchangeLayers_left p a b A hA,
    exchangeLayers_right p a b hab A hA] at h
  omega

/-- A minimum realization has an orbit obstruction at each zero layer. -/
theorem TripleCounts.exists_minimum_layers_with_orbit {q : ℕ}
    {m : V → V → V → ℕ} (hm : TripleCounts q m) (S : Finset V) (hS : large S) :
    ∃ p : Fin (3 * q) → Equiv.Perm V,
      LayerRealization m p ∧
      (∀ p' : Fin (3 * q) → Equiv.Perm V,
        LayerRealization m p' → departureSquare p S ≤ departureSquare p' S) ∧
      ∀ a, departureCount (p a) S = 0 →
        ∃ b, b ≠ a ∧ 2 ≤ departureCount (p b) S ∧
          ∀ x ∈ departureSet (p b) S, ∀ y ∈ departureSet (p b) S,
            ((p b)⁻¹ * p a).SameCycle x y := by
  obtain ⟨p, hp, hmin⟩ := hm.exists_minimum_layers S
  refine ⟨p, hp, hmin, ?_⟩
  intro a ha
  obtain ⟨-, ⟨b, hba, hb⟩⟩ := hm.layer_zero_capacity p hp.2 S hS a ha
  have hpair := pair_minimal_of_global hp hmin hba.symm
  exact ⟨b, hba, hb,
    departures_sameCycle_of_pair_minimal (p a) (p b) S ha hpair⟩

#print axioms TripleCounts.exists_minimum_layers
#print axioms exchangeLayers_realizes
#print axioms TripleCounts.exists_minimum_layers_with_orbit

end

end FractionalCuts
