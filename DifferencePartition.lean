import IncidenceRank
import DenseSide
import SlotAverage

/-!
# Partition bounds from symmetric differences

Each pair of states gives a symmetric difference of edge sets.
The split incidence cut gives a root vertex and a cut bound for each pair.
The sum of the slot incidence bounds on the two endpoints of an edge gives the edge budget.
-/

namespace RailBridge

open Finset

/-- Symmetric differences of edge sets with equal fibers give `PartitionBounds`. -/
theorem difference_partition {V E J K : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype J] [Nonempty J] [Fintype K] [DecidableEq K]
    (d : E → V × V) (hk : 4 ≤ Fintype.card K)
    (M : J → Finset E) (a : J → V → K)
    (ha : ∀ z k, Fintype.card K * (univ.filter fun j => a j z = k).card = Fintype.card J)
    (κ : (V × K) ≃ (E × Bool))
    (hd : ∀ e, d e = ((κ.symm (e,false)).1,(κ.symm (e,true)).1))
    (hm : ∀ j z k, (κ (z,k)).1 ∈ M j ↔ k = a j z)
    (W : ℝ) (hW : (Fintype.card K : ℝ) ≤ W)
    (hw : let k := (Fintype.card K : ℝ)
          6 * (k - 1) * (k - 2) ≤ (k - 3) * W)
    (hcut : ∀ f : V → Bool, PathSubtour.Nonconstant f → Fintype.card K ≤ boundary d f)
    (hdense : ∀ f : V → Bool, DenseSide d f false → DenseSide d f true → W ≤ boundary d f) :
    PartitionBounds (fun _ : J × J => d) (fun x => symmDiff (M x.1) (M x.2))
      (fun _ => 1 / (Fintype.card (J × J) : ℝ))
      (fun _ => ((Fintype.card K : ℝ) + 3) / (3 * (Fintype.card K : ℝ)^2)) := by
  let k : ℝ := (Fintype.card K : ℝ)
  have hk_pos : 0 < Fintype.card K := by omega
  have hk_rpos : 0 < k := by
    dsimp [k]
    exact_mod_cast hk_pos
  have hW_pos : 0 < W := lt_of_lt_of_le hk_rpos hW
  let w : J × J → V → ℝ := fun x v => if a x.1 v = a x.2 v then 1 / k else 1 / W
  have hT (x : J × J) (z : V) (s : K) :
      (κ (z, s)).1 ∈ symmDiff (M x.1) (M x.2) ↔
        a x.1 z ≠ a x.2 z ∧ (s = a x.1 z ∨ s = a x.2 z) := by
    rw [mem_symmDiff, hm x.1 z s, hm x.2 z s]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
      · exact ⟨h1 ▸ h2, Or.inl h1⟩
      · exact ⟨fun h => h1 (h2.trans h.symm), Or.inr h2⟩
    · rintro ⟨hne, rfl | rfl⟩
      · exact Or.inl ⟨rfl, hne⟩
      · exact Or.inr ⟨rfl, hne.symm⟩
  have hp : ∀ _ : J × J, (0 : ℝ) ≤ 1 / (Fintype.card (J × J) : ℝ) := fun _ => by positivity
  have hw_nonneg : ∀ x v, 0 ≤ w x v := by
    intro x v
    dsimp [w]
    split_ifs <;> positivity
  have hend (e : E) (b : Bool) :
      (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) *
        (if e ∈ symmDiff (M x.1) (M x.2) then 0 else w x (κ.symm (e, b)).1)) ≤
        (k + 3) / (6 * k ^ 2) := by
    let u := (κ.symm (e, b)).1
    let t := (κ.symm (e, b)).2
    have hκ : (κ (u, t)).1 = e := by
      change (κ (κ.symm (e, b))).1 = e
      rw [Equiv.apply_symm_apply]
    have hmem (x : J × J) :
        e ∈ symmDiff (M x.1) (M x.2) ↔
          a x.1 u ≠ a x.2 u ∧ (t = a x.1 u ∨ t = a x.2 u) := by
      rw [← hκ]
      exact hT x u t
    have hrew (x : J × J) :
        (if e ∈ symmDiff (M x.1) (M x.2) then 0 else w x u) =
          (if a x.1 u = a x.2 u then 1 / k else if t = a x.1 u ∨ t = a x.2 u then 0 else 1 / W) := by
      by_cases h1 : a x.1 u = a x.2 u
      · have hnot : e ∉ symmDiff (M x.1) (M x.2) := by
          rw [hmem x]
          exact fun h => h.1 h1
        simp [w, h1, hnot]
      · by_cases h2 : t = a x.1 u ∨ t = a x.2 u
        · have hin : e ∈ symmDiff (M x.1) (M x.2) := (hmem x).mpr ⟨h1, h2⟩
          simp [h1, h2, hin]
        · have hnot : e ∉ symmDiff (M x.1) (M x.2) := by
            rw [hmem x]
            exact fun h => h2 h.2
          simp [w, h1, h2, hnot]
    have hsum_eq :
        (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) *
          (if e ∈ symmDiff (M x.1) (M x.2) then 0 else w x u)) =
        (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) *
          (if a x.1 u = a x.2 u then 1 / k else if t = a x.1 u ∨ t = a x.2 u then 0 else 1 / W)) :=
      sum_congr rfl fun x _ => congrArg _ (hrew x)
    rw [show (κ.symm (e, b)).1 = u from rfl, hsum_eq]
    exact slot_incidence (fun j => a j u) (ha u) hk t W hW_pos hw
  have hbudget (e : E) :
      (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) *
        (if e ∈ symmDiff (M x.1) (M x.2) then 0 else w x (d e).1 + w x (d e).2)) ≤
        (k + 3) / (3 * k ^ 2) := by
    have hsplit :
        (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) *
          (if e ∈ symmDiff (M x.1) (M x.2) then 0 else w x (d e).1 + w x (d e).2)) =
        (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) *
          (if e ∈ symmDiff (M x.1) (M x.2) then 0 else w x (κ.symm (e, false)).1)) +
        (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) *
          (if e ∈ symmDiff (M x.1) (M x.2) then 0 else w x (κ.symm (e, true)).1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [hd e]
      split_ifs <;> ring
    rw [hsplit]
    calc
      (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) *
          (if e ∈ symmDiff (M x.1) (M x.2) then 0 else w x (κ.symm (e, false)).1)) +
        (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) *
          (if e ∈ symmDiff (M x.1) (M x.2) then 0 else w x (κ.symm (e, true)).1))
          ≤ (k + 3) / (6 * k ^ 2) + (k + 3) / (6 * k ^ 2) :=
            add_le_add (hend e false) (hend e true)
      _ = (k + 3) / (3 * k ^ 2) := by ring
  exact incidence_rank d (fun x => symmDiff (M x.1) (M x.2))
    (fun _ => 1 / (Fintype.card (J × J) : ℝ)) hp w hw_nonneg
    (fun _ => (k + 3) / (3 * k ^ 2)) hbudget
    fun x => split_incidence_cut d κ hd (a x.1) (a x.2) (symmDiff (M x.1) (M x.2))
      (hT x) W hk_pos hW hcut hdense

#print axioms difference_partition

end RailBridge
