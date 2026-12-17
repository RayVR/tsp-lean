import RankSolver
import CleanSolver

namespace TourDecomposition.GlobalPorts
open Finset TreeBalance TSPRealTours SelectedCutTours

variable {V : Type*} [LinearOrder V] [Fintype V]
local notation "PortPair" => Finset V × Finset V

/-- Add a maximum of one city to a subset of the dirty set. -/
def portSets (D : Finset V) : Finset (Finset V) :=
  D.powerset.biUnion fun s => Clean.smallSets.image fun t => s ∪ t

theorem mem_portSets (D p : Finset V) : p ∈ portSets D ↔ (p \ D).card ≤ 1 := by
  constructor
  · intro hp
    obtain ⟨s,hs,himage⟩ := mem_biUnion.mp hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp himage
    have hsD := mem_powerset.mp hs
    have hsub : (s ∪ t) \ D ⊆ t := by
      intro x hx
      obtain ⟨hxst,hxD⟩ := mem_sdiff.mp hx
      rcases mem_union.mp hxst with hxs|hxt
      · exact False.elim (hxD (hsD hxs))
      · exact hxt
    exact (card_le_card hsub).trans ((Clean.mem_smallSets t).mp ht)
  · intro hp
    let s := p ∩ D
    let t := p \ D
    have hs : s ∈ D.powerset := mem_powerset.mpr inter_subset_right
    have ht : t ∈ Clean.smallSets := (Clean.mem_smallSets t).mpr hp
    apply mem_biUnion.mpr
    refine ⟨s,hs,mem_image.mpr ⟨t,ht,?_⟩⟩
    ext x
    simp [s,t]
    tauto

theorem portSets_card_le (D : Finset V) :
    (portSets D).card ≤ 2^D.card * (Fintype.card V + 1) := by
  unfold portSets
  refine card_biUnion_le.trans ?_
  refine (sum_le_card_nsmul D.powerset
    (fun s => (Clean.smallSets.image fun t => s ∪ t).card)
    (Fintype.card V + 1) ?_).trans ?_
  · intro s _
    exact card_image_le.trans Clean.smallSets_card_le
  · rw [smul_eq_mul,card_powerset]

/-- The pool contains the two directional port sets. -/
def pools (D : Finset V → Finset V) (C : Finset V) : Finset PortPair :=
  portSets (D C) ×ˢ portSets (D C)

/-- The executable test counts only clean ports. -/
def pass (D : Finset V → Finset V) (C : Finset V) (p : PortPair) : Bool :=
  decide ((p.1 \ D C).card ≤ 1 ∧ (p.2 \ D C).card ≤ 1)

theorem pass_eq_true (D : Finset V → Finset V) (C : Finset V) (p : PortPair) :
    pass D C p = true ↔ p ∈ pools D C := by
  simp [pass,pools,mem_portSets]

omit [Fintype V] in
private theorem image_sdiff_card_le {E : Finset (V × V)} {f : V × V → V}
    {D : Finset V}
    (hname : ∀ e ∈ E, e.1 ∈ D ∨ e.2 ∈ D → f e ∈ D)
    (hclean : (E.filter fun e => e.1 ∉ D ∧ e.2 ∉ D).card ≤ 1) :
    (E.image f \ D).card ≤ 1 := by
  have hsub : E.image f \ D ⊆ (E.filter fun e => e.1 ∉ D ∧ e.2 ∉ D).image f := by
    intro x hx
    obtain ⟨hximage,hxD⟩ := mem_sdiff.mp hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hximage
    apply mem_image.mpr
    refine ⟨e,mem_filter.mpr ⟨he,?_,?_⟩,rfl⟩
    · intro hdirty
      exact hxD (hname e he (Or.inl hdirty))
    · intro hdirty
      exact hxD (hname e he (Or.inr hdirty))
  exact (card_le_card hsub).trans (card_image_le.trans hclean)

/-- Compatible local names give a maximum of one clean port in each direction. -/
theorem rankSolve_local_exact (T : BinTree V) (hT : T.DisjointSubtrees)
    (hu : T.leaves = univ) (D : Finset V → Finset V)
    (f : V × V → V) (hf : ∀ e, f e = e.1 ∨ f e = e.2)
    (hname : ∀ C ∈ T.sides, ∀ e,
      decide (e.1 ∈ C) ≠ decide (e.2 ∈ C) →
      (e.1 ∈ D C ∨ e.2 ∈ D C) → f e ∈ D C)
    (q : V → V → ℚ) (r : V) (hs : ∀ u v, q u v = q v u)
    (hg : ∀ C ∈ T.sides, ∀ u v x y,
      u ∉ C → x ∉ C → v ∈ C → y ∈ C →
      u ∉ D C → v ∉ D C → x ∉ D C → y ∉ D C →
      u ≠ x → v ≠ y → q u x + q v y ≤ q u v + q x y) :
    let c := fun u v => (q u v : ℝ)
    IsTour r (rankSolve q r (pass D) T) ∧ ∀ l, IsTour r l →
      pathCost c r (rankSolve q r (pass D) T) r ≤ pathCost c r l r := by
  intro c
  let side := fun (C : Finset V) (v : V) => decide (v ∈ C)
  obtain ⟨l,ht,ho,hcuts⟩ := simultaneous_weak_cuts c
    (fun u v => by change (q u v : ℝ) = (q v u : ℝ); exact_mod_cast hs u v)
    side T.sides D r (compatible_sets (T.toSplitSystem hT hu)) (by
      intro C hC u v x y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
      dsimp only [c]
      exact_mod_cast hg C hC u v x y (by simpa [side] using h₁)
        (by simpa [side] using h₂) (by simpa [side] using h₃)
        (by simpa [side] using h₄) h₅ h₆ h₇ h₈ h₉ h₁₀)
  refine rankSolve_exact q r (pass D) (pools D) (pass_eq_true D)
    T hT hu f hf ht ho ?_
  intro C hC
  have hside : C ∈ T.sides := mem_union_left _ hC
  have hforward : ((entries (side C) r l).image f \ D C).card ≤ 1 := by
    apply image_sdiff_card_le
    · intro e he hdirty
      have he' := mem_entries.mp he
      apply hname C hside e
      · simp [side,he'.2.1,he'.2.2]
      · exact hdirty
    · simpa using (hcuts C hside).1
  have hbackward : ((entries (side C)ᶜ r l).image f \ D C).card ≤ 1 := by
    apply image_sdiff_card_le
    · intro e he hdirty
      have he' := mem_entries.mp he
      have h₁ : side C e.1 = true := by simpa using he'.2.1
      have h₂ : side C e.2 = false := by simpa using he'.2.2
      apply hname C hside e
      · change side C e.1 ≠ side C e.2
        simp [h₁,h₂]
      · exact hdirty
    · simpa using (hcuts C hside).2.1
  rw [ports_owned f hf C ht]
  apply (pass_eq_true D C _).mpr
  rw [pools,mem_product,mem_portSets,mem_portSets]
  have heq : (fun v => decide (v ∉ C)) = (side C)ᶜ := by
    funext v
    simp [side]
  rw [heq]
  exact ⟨hforward,hbackward⟩

/-- A width limit on local dirty sets gives a bound on each table. -/
theorem rankRunTable_card (D : Finset V → Finset V) (k : ℕ)
    (hk : ∀ C, (D C).card ≤ k) (q : V → V → ℚ) (r : V) (t : BinTree V) :
    (TourDecomposition.rankRunTable q r (pass D) t).card ≤
      4 * 16^k * (Fintype.card V + 1)^2 := by
  refine (TourDecomposition.rankRunTable_card q r (pass D) (pools D)
    (pass_eq_true D) t (k+1) ?_).trans ?_
  · intro p hp
    rw [pools,mem_product,mem_portSets,mem_portSets] at hp
    constructor
    · have hi := (card_le_card (inter_subset_right : p.1 ∩ D t.leaves ⊆ D t.leaves)).trans (hk _)
      have he := card_sdiff_add_card_inter p.1 (D t.leaves)
      omega
    · have hi := (card_le_card (inter_subset_right : p.2 ∩ D t.leaves ⊆ D t.leaves)).trans (hk _)
      have he := card_sdiff_add_card_inter p.2 (D t.leaves)
      omega
  · have hpool : (pools D t.leaves).card ≤
        (2^k * (Fintype.card V + 1))^2 := by
      rw [pools,card_product,pow_two]
      exact Nat.mul_le_mul
        ((portSets_card_le _).trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by omega) (hk _))))
        ((portSets_card_le _).trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by omega) (hk _))))
    calc
      (pools D t.leaves).card * 2 ^ (2 * (k + 1)) ≤
          (2^k * (Fintype.card V + 1))^2 * 2 ^ (2 * (k + 1)) :=
        Nat.mul_le_mul_right _ hpool
      _ = 4 * 16^k * (Fintype.card V + 1)^2 := by
        have h₁ : 2 ^ (2 * (k + 1)) = 4 * 4^k := by
          calc
            2 ^ (2 * (k + 1)) = 2^(2*k) * 2^2 := by rw [show 2*(k+1)=2*k+2 by omega,pow_add]
            _ = 4^k * 4 := by rw [pow_mul]; norm_num
            _ = 4 * 4^k := by ac_rfl
        have h₂ : (2^k * (Fintype.card V + 1))^2 =
            4^k * (Fintype.card V + 1)^2 := by
          rw [mul_pow,show (2^k)^2 = 4^k by
            calc
              (2^k)^2 = 2^(k*2) := (pow_mul 2 k 2).symm
              _ = 2^(2*k) := by rw [Nat.mul_comm]
              _ = (2^2)^k := pow_mul 2 2 k
              _ = 4^k := by norm_num]
        have h₃ : 4^k * 4^k = 16^k := by rw [← mul_pow]; norm_num
        rw [h₁,h₂,← h₃]
        ring

/-- Select a dirty endpoint if possible. If the edge is clean, select the source. -/
def dirtyName (D : Finset V) (e : V × V) : V :=
  if e.1 ∈ D then e.1 else if e.2 ∈ D then e.2 else e.1

omit [Fintype V] in
theorem dirtyName_endpoint (D : Finset V) (e : V × V) :
    dirtyName D e = e.1 ∨ dirtyName D e = e.2 := by
  simp only [dirtyName]
  split_ifs <;> simp

omit [Fintype V] in
theorem dirtyName_mem (D : Finset V) (e : V × V)
    (h : e.1 ∈ D ∨ e.2 ∈ D) : dirtyName D e ∈ D := by
  rcases h with h|h
  · simp [dirtyName,h]
  · by_cases h₁ : e.1 ∈ D <;> simp [dirtyName,h,h₁]

/-- One global dirty set gives an exact solver on the initial tree. -/
theorem rankSolve_global_exact (T : BinTree V) (hT : T.DisjointSubtrees)
    (hu : T.leaves = univ) (D : Finset V)
    (q : V → V → ℚ) (r : V) (hs : ∀ u v, q u v = q v u)
    (hg : ∀ C ∈ T.sides, ∀ u v x y,
      u ∉ C → x ∉ C → v ∈ C → y ∈ C →
      u ∉ D → v ∉ D → x ∉ D → y ∉ D →
      u ≠ x → v ≠ y → q u x + q v y ≤ q u v + q x y) :
    let c := fun u v => (q u v : ℝ)
    IsTour r (rankSolve q r (pass fun _ => D) T) ∧ ∀ l, IsTour r l →
      pathCost c r (rankSolve q r (pass fun _ => D) T) r ≤ pathCost c r l r := by
  apply rankSolve_local_exact T hT hu (fun _ => D) (dirtyName D)
    (dirtyName_endpoint D)
  · exact fun C hC e _ hdirty => dirtyName_mem D e hdirty
  · exact hs
  · exact hg

theorem rankRunTable_global_card (D : Finset V) {k : ℕ} (hk : D.card ≤ k)
    (q : V → V → ℚ) (r : V) (t : BinTree V) :
    (TourDecomposition.rankRunTable q r (pass fun _ => D) t).card ≤
      4 * 16^k * (Fintype.card V + 1)^2 :=
  rankRunTable_card (fun _ => D) k (fun _ => hk) q r t

#print axioms mem_portSets
#print axioms portSets_card_le
#print axioms rankSolve_local_exact
#print axioms rankRunTable_card
#print axioms rankSolve_global_exact
#print axioms rankRunTable_global_card

end TourDecomposition.GlobalPorts
