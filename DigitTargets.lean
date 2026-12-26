import LabelTargets
import DigitHeights

/-!
# Four thirds on translates in a single cyclic group

The same short list of shifts applies at every residue. The number of
residues for each city and the number of shifts can grow arbitrarily
slowly. The size of each input is a multiple of the number of labels.
There is no additive allowance.
-/

namespace RailBridge.Digits
open Finset FractionalCuts TSPRealTours PathMinimum RailBridge.Layers

/-- The ambient group and its generators are fixed by L and the number
of digits. Only the marked subset and its subtour point can vary. -/
structure Input (d : ℕ) (g : ℕ → ℕ) (s n L D : ℕ)
    {W : Type} [Fintype W] [DecidableEq W]
    (u : W → ZMod ((2*L+1)^D)) (y : W → W → ℝ) : Prop where
  size : 3 ≤ Fintype.card W
  large : n ≤ Fintype.card W
  multiple : s ∣ Fintype.card W
  side : 0 < L
  digits : D = (s*s)^2
  steps : 3^D ≤ g (Fintype.card W)
  sites : (2*L+1)^D ≤ g (Fintype.card W) * Fintype.card W
  distinct : Function.Injective u
  feasible : SubtourFeasible y
  uniform : ∀ i j, y i j = 0 ∨ y i j = 1 / (d : ℝ)
  bipartite : ∃ z : W → Bool, ∀ i j, z i = z j → y i j = 0
  short : ∀ i j, 0 < y i j → distance L D (u i) (u j) ≤ s*s

/-- A single choice of cyclic labels must bound all integer heights
with unit variation on the common translations. -/
def ShiftTest (d : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∃ s n : ℕ, t ≤ s ∧
  ∀ (W : Type) [Fintype W] [DecidableEq W] (L D : ℕ)
    (u : W → ZMod ((2*L+1)^D)) (y : W → W → ℝ), Input d g s n L D u y →
    ∃ h : W → ZMod s, ShiftBound L D u h
      (4/3 * objective (fun i j => (distance L D (u i) (u j) : ℝ)) y)

variable {d : ℕ} {g : ℕ → ℕ}

theorem shifts_of_paths (H : PathTest (4/3) d) (hd : 0 < d) (g : ℕ → ℕ) :
    ShiftTest d g := by
  have ht := (uniform_iff_paths (by norm_num : (0 : ℝ) ≤ 4/3) hd).mpr H
  intro t _
  refine ⟨t,0,le_rfl,?_⟩
  intro W _ _ L D u y h
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by have := h.size; omega)
  obtain ⟨z,hz⟩ := h.bipartite
  let c (i j) := (distance L D (u i) (u j) : ℝ)
  obtain ⟨l,hl,hcost⟩ := ht W h.size (Classical.arbitrary W) y h.feasible h.uniform z hz c
    (fun i j => by unfold c; rw [distance_symm L D (u i)])
    (fun i => by simp [c,distance_self]) (fun i j => Nat.cast_nonneg _)
    (fun i j k => by unfold c; exact_mod_cast distance_triangle L D (u i) (u j) (u k))
  obtain ⟨h',σ,ha,he⟩ := tour_labels c hl h.multiple
  exact ⟨h',ShiftBound.of_perm σ ha (he.trans_le hcost)⟩

private theorem site_bound {L D N : ℕ} (hl : 0 < L) (hd : 3^D ≤ (g N).sqrt)
    (hv : L^D ≤ (g N).sqrt * N) : (2*L+1)^D ≤ g N * N := calc
  _ ≤ (3*L)^D := Nat.pow_le_pow_left (by omega) _
  _ = 3^D * L^D := mul_pow _ _ _
  _ ≤ (g N).sqrt * ((g N).sqrt * N) := Nat.mul_le_mul hd hv
  _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sqrt_le _)

/-- The order threshold comes after the choice of scales. It absorbs
the factor for the larger digit range. -/
theorem ShiftTest.cyclic (H : ShiftTest d g) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    CyclicTest d (fun m => (g m).sqrt) := by
  intro t ht
  obtain ⟨s,n,hs,hh⟩ := H t ht
  let D := (s*s)^2
  obtain ⟨n',hn'⟩ := hg (3^D * 3^D)
  refine ⟨s,s,max n n',hs,hs,?_⟩
  intro W A _ _ _ u y h
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by have := h.size; omega)
  obtain ⟨hn,hn₂⟩ := max_le_iff.mp h.large
  have hD : Fintype.card A = D := h.dimension
  have hs' : 0 < s := by omega
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by rw [hD]; unfold D; positivity)
  obtain ⟨L,hv,hu⟩ := h.box
  rw [hD] at hv
  have hl : 0 < L := Nat.zero_lt_of_lt (hu (Classical.arbitrary W) (Classical.arbitrary A))
  have hk := Nat.le_sqrt.mpr (hn' _ hn₂)
  let e := (Fintype.equivFinOfCardEq hD).symm
  let v := encode L e u
  have he (i j) : distance L D (v i) (v j) = boxDist u i j := encode_isometry e hu i j
  have hi : Input d g s n L D v y := by
    refine ⟨h.size,hn,h.multiple,hl,rfl,hk.trans (Nat.sqrt_le_self _),site_bound hl hk hv,
      encode_injective e hu h.distinct,h.feasible,h.uniform,h.bipartite,?_⟩
    intro i j hy
    rw [he]
    have hsq : s ≤ s*s := Nat.le_mul_of_pos_left _ (by omega)
    exact (h.steps i j hy).elim (fun h₁ => by omega) And.right
  obtain ⟨l,hb⟩ := hh W L D v y hi
  obtain ⟨σ,ha,hcost⟩ := hb.perm
  simp_rw [he] at hcost
  refine CyclicAssignment.of_perm l σ (le_trans ?_
    (hcost.trans (le_add_of_nonneg_right (by positivity))))
  apply sum_le_sum
  intro i _
  rw [stepPrice,if_pos (ha i)]
  exact min_le_left _ _

theorem paths_iff_shifts (hd : 0 < d) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    PathTest (4/3) d ↔ ShiftTest d g := by
  refine ⟨fun h => shifts_of_paths h hd _,fun h =>
    (paths_iff_cyclic hd (g := fun m => (g m).sqrt) ?_).mpr (h.cyclic hg)⟩
  intro t
  obtain ⟨n,hn⟩ := hg (t*t)
  exact ⟨n,fun m hm => Nat.le_sqrt.mpr (hn m hm)⟩

#print axioms paths_iff_shifts

end RailBridge.Digits

namespace SymmetricLimits
open RailBridge.Digits

variable {g : ℕ → ℕ}

theorem half_integral_iff_shifts (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    HalfIntegralBound ↔ ShiftTest 2 g :=
  half_integral_iff_paths.trans (paths_iff_shifts (by decide) hg)

theorem four_thirds_iff_shifts (b : ℕ) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    FourThirdsBound ↔ ∀ d : ℕ, b < d → ShiftTest d g := by
  rw [four_thirds_iff_paths b]
  exact forall_congr' fun _ => forall_congr' fun _ => paths_iff_shifts (by omega) hg

#print axioms four_thirds_iff_shifts
#print axioms half_integral_iff_shifts

end SymmetricLimits
