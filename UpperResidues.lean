import FiveResidues
import FourTerminals
import SmallCeiling

/-!
# The two largest possible split counts

The count of active labels and the joint cost of four terminal shores
exclude a ceiling price sum of at least the target minus two.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- A count within two units of three times the gap forces a small sum of radii. -/
theorem top_split_charge (hu : TripleWeights U) {k : ℕ} (hk : 2 ≤ k)
    (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (g : ℕ)
    (hgap : L.card + (∑ i, q i) + g = k * ((L.card + ∑ i, q i) ⌈/⌉ k))
    (hrem : 5*k < L.card + ∑ i, q i % k)
    (htop : 3*g ≤ L.card + 2) (hsmall : L.card < 3*g)
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ)) :
    (∑ i, residueCharge k (q i)) + 2*k < L.card + g := by
  let ρ := ∑ i, residueCharge k (q i)
  let X := (univ.filter fun i => ¬ k ∣ q i).card
  let Z := weigh U (triError k q (lengthSum L)) + totalSpare U L
  have hp : 0 < k := by omega
  have hgap' : k * ((L.card + ∑ i, q i) ⌈/⌉ k) - (L.card + ∑ i, q i) = g := by omega
  have hbudget := triangle_budget hu hp q L he hbad
  rw [hgap'] at hbudget
  change Z + (L.card:ℝ) < 3*(g:ℝ) at hbudget
  have htop' : 3*(g:ℝ) ≤ (L.card:ℝ) + 2 := by exact_mod_cast htop
  have hZ : Z < 2 := by linarith only [htop',hbudget]
  by_contra! h
  change _ ≤ ρ + 2*k at h
  have hpart := residue_partition hp q
  change ρ + _ = k * X at hpart
  have hx : 4 ≤ X := by
    by_contra! hu'
    have hle := Nat.mul_le_mul_left k (show X ≤ 3 by omega)
    omega
  have h4 : 4 ≤ (terminalSides L).card := by
    by_contra! ht
    have hn := terminal_charges hu hp q hm hl (by omega) he
    have hX : (4:ℝ) ≤ X := by exact_mod_cast hx
    have ht' : ((terminalSides L).card:ℝ) ≤ 3 := by
      exact_mod_cast (show (terminalSides L).card ≤ 3 by omega)
    change (X:ℝ) ≤ Z + _ at hn
    linarith
  have hfour := (four_terminal_budget hu hk r q L hm he h4).2 hZ
  change 3*(ρ:ℝ) + 8*k ≤ 4*(L.card:ℝ) + ((k:ℝ)+1)*Z at hfour
  have hr : (L.card:ℝ) + g ≤ ρ + 2*(k:ℝ) := by exact_mod_cast h
  have hmul := mul_lt_mul_of_pos_left hZ (show 0 < (k:ℝ) by positivity)
  linarith only [hfour,hr,hbudget,hmul]

#print axioms top_split_charge

/-- At the two largest split counts, the ceiling prices have deficit three.
At the largest count, at least four terminal sides are necessary. -/
theorem top_split_ceiling (hu : TripleWeights U) {k : ℕ} (hk : 2 ≤ k)
    (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (g : ℕ) (hg : g < k)
    (hgap : L.card + (∑ i, q i) + g = k * ((L.card + ∑ i, q i) ⌈/⌉ k))
    (hrem : 5*k < L.card + ∑ i, q i % k)
    (htop : 3*g ≤ L.card + 2) (hsmall : L.card < 3*g)
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ)) :
    let ρ := ∑ i, residueCharge k (q i)
    let M := (L.card + ∑ i, q i) ⌈/⌉ k
    let p := fun i => q i ⌈/⌉ k
    let X := (univ.filter fun i => ¬ k ∣ q i).card
    ρ < k ∧ ρ + 3*k = L.card + g ∧ (∑ i, p i) + 3 = M ∧
      (∀ i j, p i + p j ≤ 2 * armPrice k q (lengthSum L) i j) ∧
      3 ≤ X ∧ X ≤ ρ ∧ (L.card + 1 = 3*g → 4 ≤ (terminalSides L).card) := by
  intro ρ M p X
  have hp : 0 < k := by omega
  have ht : ρ + 2*k < L.card + g :=
    top_split_charge hu hk r L q hm hl he g hgap hrem htop hsmall hbad
  have htotal : k*(∑ i, p i) = (∑ i, q i) + ρ := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => ceiling_product hp
  have hpm : (∑ i, p i) + 2 < M := by
    apply Nat.lt_of_mul_lt_mul_left (a := k)
    rw [mul_add,htotal]
    change _ = k*M at hgap
    omega
  have h3 : ρ + 3*k ≤ L.card + g := by
    have hh := Nat.mul_le_mul_left k (show (∑ i, p i) + 3 ≤ M by omega)
    rw [mul_add,htotal] at hh
    change _ = k*M at hgap
    omega
  have hρ : ρ < k := by omega
  obtain ⟨hs,hc,hvalid⟩ := small_ceiling hk q L g hgap hg (by omega) hsmall hρ he
  change ρ + 3*k = _ at hc
  have hpart := residue_partition hp q
  change ρ + _ = k * X at hpart
  have hX : 3 ≤ X := by
    apply Nat.le_of_not_lt
    intro hlt
    have := Nat.mul_le_mul_left k (show X ≤ 2 by omega)
    omega
  have hr : X ≤ ρ := by
    have hH : (∑ i, q i % k) ≤ (k-1) * X := residue_mass_le hp q
    rw [Nat.sub_mul,one_mul] at hH
    omega
  refine ⟨hρ,hc,hs,hvalid,hX,hr,?_⟩
  intro h1
  apply Nat.le_of_not_lt
  intro hlow
  have hbudget := triangle_budget hu hp q L he hbad
  have hgap' : k * ((L.card + ∑ i, q i) ⌈/⌉ k) - (L.card + ∑ i, q i) = g := by omega
  rw [hgap'] at hbudget
  have hx := terminal_charges hu hp q hm hl (by omega) he
  have h1' : (L.card:ℝ)+1 = 3*g := by exact_mod_cast h1
  have h3' : (3:ℝ) ≤ X := by exact_mod_cast hX
  have ht' : ((terminalSides L).card:ℝ) ≤ 3 := by
    exact_mod_cast (show (terminalSides L).card ≤ 3 by omega)
  change (X:ℝ) ≤ _ at hx
  linarith only [hbudget,hx,h1',h3',ht']

#print axioms top_split_ceiling
end
end HalfCuts
