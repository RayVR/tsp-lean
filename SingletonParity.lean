import SingletonCuts
import CoveredParity

/-!
# The cost of singleton parts

A singleton contributes one quarter to the mean component excess.
Each larger part contributes one eighth. The root removes one term.
The estimate suffices if the number of singletons is small or if no edge joins two of them.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] in
private theorem levels_sum {C : Finset (Finset V)} (r : ↥C) :
    ∑ u ∈ univ.erase r, 1 / (2 : ℝ) ^ (if u.val.card = 1 then 2 else 3 : ℕ) ≤
      ((C.card : ℝ) + (C.filter fun A => A.card = 1).card - 1) / 8 := by
  let F : ↥C → ℝ := fun u => 1 / (2 : ℝ) ^ (if u.val.card = 1 then 2 else 3 : ℕ)
  have he : 8 * (∑ u, F u) = (C.card : ℝ) + (C.filter fun A => A.card = 1).card := by
    let D : Finset V → ℝ := fun A => 1 + if A.card = 1 then 1 else 0
    calc
      _ = ∑ u ∈ C.attach, D u.val := by
        rw [mul_sum]
        apply sum_congr rfl
        intro u _
        dsimp only [D, F]
        split <;> norm_num
      _ = ∑ A ∈ C, D A := sum_attach C D
      _ = _ := by simp [D, sum_add_distrib, sum_boole]
  have hr : 1 ≤ 8 * F r := by dsimp only [F]; split <;> norm_num
  change (∑ u ∈ univ.erase r, F u) ≤ _
  rw [← add_sum_erase _ F (mem_univ r)] at he
  linarith only [hr, he]

variable [Nonempty V]

theorem mixed_rank (hw : VoidLaw g w) (D : Finset E)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card ∧ Even (border g A).card) :
    let C := (clusters g D univ).parts
    ∑ X : Finset E, w X * (((clusters g (X ∪ D) univ).parts.card : ℝ) - 1) ≤
      ((C.card : ℝ) + (C.filter fun A => A.card = 1).card - 1) / 8 := by
  intro C
  obtain ⟨hs,hf,he⟩ := free_fibres g D
  obtain ⟨r,hr⟩ := quotient_levels D h4 h6
  letI : Nonempty ↥C := ⟨r⟩
  refine (projected_excess hs hw (fun v u h => (hf v u).mp h) he).trans ?_
  rw [cycle_average]
  exact (root_average hr).trans (levels_sum r)

omit [Nonempty V] in
theorem volume_mix (D : Finset E)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card ∧ Even (border g A).card)
    (hok : let C := (clusters g D univ).parts
           let L := C.filter fun A => A.card = 1
           2 * L.card ≤ 3 * (C.card - L.card + 1) ∨
            ∀ e : E, (g e).1 ≠ (g e).2 → {(g e).1} ∈ C → {(g e).2} ∉ C) :
    let C := (clusters g D univ).parts
    3 * (C.card + (C.filter fun A => A.card = 1).card) ≤ 2 * (univ \ D).card + 3 := by
  intro C
  let L := C.filter fun A => A.card = 1
  change 3 * (C.card + L.card) ≤ _
  change 2 * L.card ≤ 3 * (C.card - L.card + 1) ∨ _ at hok
  have hsub : L.card ≤ C.card := card_le_card (filter_subset _ _)
  by_cases hm : 2 ≤ C.card
  · have hsum : 4 * L.card + 6 * (C.card - L.card) ≤
        2 * (univ \ D).card + (if C.card = 2 then 2 else 0) :=
      sparse_budget D h4 (fun A h h' => (h6 A h h').1) hm
    rcases hok with h | h
    · split at hsum <;> omega
    · have hi : 4 * L.card ≤ (univ \ D).card := single_budget D h4 h
      split at hsum <;> omega
  by_cases hL : L.card = 0
  · omega
  obtain ⟨A, hA⟩ := card_pos.mp (Nat.pos_of_ne_zero hL)
  obtain ⟨hAC, hA1⟩ := mem_filter.mp hA
  obtain ⟨u, rfl⟩ := card_eq_one.mp hA1
  have hne := card_pos.mp (show 0 < (border g {u}).card by rw [h4]; omega)
  obtain ⟨e, he⟩ := hne
  have hdiff := border_off he
  have hmem : ∀ z, z ∈ ({u} : Finset V) := by
    intro z
    have hzc : (clusters g D univ).part z ∈ C :=
      (clusters g D univ).part_mem.mpr (mem_univ _)
    have heq := card_le_one.mp (by omega : C.card ≤ 1) _ hzc _ hAC
    exact heq ▸ (clusters g D univ).mem_part_self.mpr (mem_univ z)
  exact (hdiff ((mem_singleton.mp (hmem _)).trans (mem_singleton.mp (hmem _)).symm)).elim


end
end RailBridge.Uniform

/-!
# The parity test with singleton components

Count a part with one vertex as two units and each larger part as one unit.
A bound on this total implies the parity inequality for the specified price set.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

variable [Nonempty V] {P : Finset E}

theorem mixed_colors (hj : Joins g univ univ) (he : EvenState g univ)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card ∧ Even (border g A).card) (D : Finset E) :
    let C := (clusters g D univ).parts
    ∑ X : Finset E, cycleWeight g X *
      ((((clusters g (X ∪ D) univ).parts.card : ℝ) - 1) +
       (((clusters g ((univ \ X) ∪ D) univ).parts.card : ℝ) - 1)) ≤
      ((C.card : ℝ) + (C.filter fun A => A.card = 1).card - 1) / 4 := by
  intro C
  let F := fun X : Finset E => ((clusters g (X ∪ D) univ).parts.card : ℝ) - 1
  simp_rw [mul_add, sum_add_distrib]
  rw [opposite_mass he F]
  have h := mixed_rank (cycle_law hj) D h4 h6
  unfold C
  linarith

theorem volume_parity (hj : Joins g univ univ) (he : EvenState g univ)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card ∧ Even (border g A).card)
    (hp : let C := (clusters g (univ \ P) univ).parts
          3 * (C.card + (C.filter fun A => A.card = 1).card) ≤ 2 * P.card + 3)
    (f : Finset E → V → V)
    (hf : ∀ X e, e ∈ X ∨ e ∉ P → f X (g e).1 = f X (g e).2) :
    ∑ X : Finset E, cycleWeight g X * (((X ∩ P).card : ℝ) +
      2 * (((univ.image (f X)).card - 1 : ℕ) : ℝ)) ≤ ∑ _e ∈ P, (2 : ℝ) / 3 := by
  let D := univ \ P
  let C := (clusters g D univ).parts
  have hw := cycle_law hj
  have hl : (∑ X : Finset E, cycleWeight g X * (((univ.image (f X)).card - 1 : ℕ) : ℝ)) ≤
      ((C.card : ℝ) + (C.filter fun A => A.card = 1).card - 1) / 8 := by
    refine le_trans ?_ (mixed_rank hw D h4 h6)
    refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (label_bound _ ?_) (hw.1 X)
    intro e hx
    exact hf X e ((mem_union.mp hx).imp_right fun h => (mem_sdiff.mp h).2)
  have hn : 3 * ((C.card : ℝ) + (C.filter fun A => A.card = 1).card) ≤ 2 * (P.card : ℝ) + 3 := by
    exact_mod_cast hp
  simp_rw [mul_add, sum_add_distrib, mul_left_comm (cycleWeight g _) (2:ℝ)]
  rw [edge_mean he hw, ← mul_sum, sum_const, nsmul_eq_mul]
  linarith only [hl, hn]

theorem mixed_parity (hj : Joins g univ univ) (he : EvenState g univ)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card ∧ Even (border g A).card)
    (hok : let C := (clusters g (univ \ P) univ).parts
           let L := C.filter fun A => A.card = 1
           2 * L.card ≤ 3 * (C.card - L.card + 1) ∨
            ∀ e : E, (g e).1 ≠ (g e).2 → {(g e).1} ∈ C → {(g e).2} ∉ C)
    (f : Finset E → V → V)
    (hf : ∀ X e, e ∈ X ∨ e ∉ P → f X (g e).1 = f X (g e).2) :
    ∑ X : Finset E, cycleWeight g X * (((X ∩ P).card : ℝ) +
      2 * (((univ.image (f X)).card - 1 : ℕ) : ℝ)) ≤ ∑ _e ∈ P, (2 : ℝ) / 3 := by
  apply volume_parity hj he h4 h6 _ f hf
  have h := volume_mix (univ \ P) h4 h6 hok
  rwa [show univ \ (univ \ P) = P by ext; simp] at h


end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.mixed_rank
#print axioms RailBridge.Uniform.volume_parity
#print axioms RailBridge.Uniform.mixed_colors
#print axioms RailBridge.Uniform.mixed_parity
