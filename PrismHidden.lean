import PrismRecovery
import PrismAlgorithm
import SAPrismGauge

/-!
Executable recovery gives an exact tour and the standard Sherali--Adams value.
-/

namespace PrismHidden

open Finset PrismRecovery TSPRealTours StandardSA

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Cast a rational table to a real cost table. -/
def realCost (c : V → V → ℚ) (u v : V) : ℝ := c u v

/-- Cast the potential calculated from the input table. -/
def realPotential (c : V → V → ℚ) (u : V) : ℝ := recoveredPotential c u

/-- Make a tour from the ordered column pairs of the input table. -/
def hiddenTour (c : V → V → ℚ) (a : V) : List V :=
  match Fintype.card V / 2 with
  | 0 => []
  | n + 1 =>
      let ps := orderedPairs c a
      if hlen : ps.length = n + 1 then
        (PrismAlgorithm.tour n).map (decodePair ps hlen)
      else []

section Recovery

variable {p : ℕ} {c : V → V → ℚ} {a : V}
variable (e : V ≃ Fin p × Bool) (q : V → ℚ)
variable (hshift : IsShiftedPrism e q c) (hp : 3 ≤ p)

omit [LinearOrder V] in
private theorem columnCount_eq
    (e : V ≃ Fin p × Bool) (q : V → ℚ) (hshift : IsShiftedPrism e q c) :
    Fintype.card V / 2 = p := by
  have hc := IsShiftedPrism.card_eq hshift
  simp only [Fintype.card_fin] at hc
  omega

private theorem recoveredPairs_length
    (e : V ≃ Fin p × Bool) (q : V → ℚ) (hshift : IsShiftedPrism e q c) (hp : 3 ≤ p)
    (a : V) :
    (orderedPairs c a).length = p := by
  simpa using orderedPairs_length hshift (by simpa using hp) a

private theorem recoveredPairs_nodup
    (e : V ≃ Fin p × Bool) (q : V → ℚ) (hshift : IsShiftedPrism e q c) (hp : 3 ≤ p)
    (a : V) :
    (flattenPairs (orderedPairs c a)).Nodup :=
  orderedPairs_flatten_nodup hshift (by simpa using hp) a

private theorem decode_bijective
    (e : V ≃ Fin p × Bool) (q : V → ℚ) (hshift : IsShiftedPrism e q c) (hp : 3 ≤ p)
    (a : V) :
    Function.Bijective (decodePair (orderedPairs c a) (recoveredPairs_length e q hshift hp a)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨decodePair_injective _ _ (recoveredPairs_nodup e q hshift hp a), ?_⟩
  have hc := IsShiftedPrism.card_eq hshift
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc ⊢
  omega

private noncomputable def decoder
    (e : V ≃ Fin p × Bool) (q : V → ℚ) (hshift : IsShiftedPrism e q c) (hp : 3 ≤ p)
    (a : V) :
    Fin p × Bool ≃ V :=
  Equiv.ofBijective
    (decodePair (orderedPairs c a) (recoveredPairs_length e q hshift hp a))
    (decode_bijective e q hshift hp a)

private theorem decoder_root :
    decoder e q hshift hp a (⟨0, by omega⟩, false) = a := by
  change decodePair (orderedPairs c a) (recoveredPairs_length e q hshift hp a)
    (⟨0, by omega⟩, false) = a
  rfl

private theorem baseCost_decoder (x y : Fin p × Bool) :
    baseCost (e (decoder e q hshift hp a x)) (e (decoder e q hshift hp a y)) = baseCost x y := by
  let ps := orderedPairs c a
  let hlen : ps.length = p := recoveredPairs_length e q hshift hp a
  have hord := orderedPairs_isColumnOrder hshift (by simpa using hp) a
  have hcols : (ps.map fun z => (e z.1).1).Nodup := hord.2.1
  have hcoord (z : Fin p × Bool) :
      (e (decodePair ps hlen z)).1 = (e (ps[z.1.val]'(by omega)).1).1 ∧
      (e (decodePair ps hlen z)).2 = if z.2 then !(e a).2 else (e a).2 := by
    have hz : ps[z.1.val]'(by omega) ∈ ps := List.getElem_mem (by omega)
    obtain ⟨hcol, hfirst, hsecond⟩ := orderedPairs_orientation hshift
      (by simpa using hp) a hz
    rcases z with ⟨i, b⟩
    cases b with
    | false => simp [decodePair, hfirst]
    | true => simp [decodePair, hcol.symm, hsecond]
  have hfst :
      (e (decodePair ps hlen x)).1 = (e (decodePair ps hlen y)).1 ↔ x.1 = y.1 := by
    rw [(hcoord x).1, (hcoord y).1]
    have hx : (ps.map fun z => (e z.1).1)[x.1.val]'(by simp [hlen]) =
        (e (ps[x.1.val]'(by omega)).1).1 := by simp
    have hy : (ps.map fun z => (e z.1).1)[y.1.val]'(by simp [hlen]) =
        (e (ps[y.1.val]'(by omega)).1).1 := by simp
    rw [← hx, ← hy, List.Nodup.getElem_inj_iff hcols]
    exact Fin.val_inj
  have hsnd :
      (e (decodePair ps hlen x)).2 = (e (decodePair ps hlen y)).2 ↔ x.2 = y.2 := by
    rw [(hcoord x).2, (hcoord y).2]
    cases x.2 <;> cases y.2 <;> cases (e a).2 <;> simp
  change baseCost
      (e (decodePair ps hlen x)) (e (decodePair ps hlen y)) = baseCost x y
  unfold baseCost
  simp only [hfst, hsnd]

private theorem decoder_cost {u v : V} (huv : u ≠ v) :
    realCost c u v =
      CombGap.cost ((decoder e q hshift hp a).symm u) ((decoder e q hshift hp a).symm v) +
        realPotential c u + realPotential c v := by
  rw [show realCost c u v = (c u v : ℝ) from rfl, hshift u v huv]
  unfold realPotential
  rw [recoveredPotential_eq hshift (by simpa using hp) u,
    recoveredPotential_eq hshift (by simpa using hp) v]
  simp only [Rat.cast_add, realPotential]
  rw [baseCost_cast_eq]
  have hb := baseCost_decoder (a := a) e q hshift hp
    ((decoder e q hshift hp a).symm u) ((decoder e q hshift hp a).symm v)
  simp only [Equiv.apply_symm_apply] at hb
  have hbr : CombGap.cost (e u) (e v) =
      CombGap.cost ((decoder e q hshift hp a).symm u)
        ((decoder e q hshift hp a).symm v) := by
    rw [← baseCost_cast_eq, ← baseCost_cast_eq]
    exact_mod_cast hb
  rw [hbr]

private theorem pathCost_formula {r : V} {l : List V} (htour : IsTour r l) :
    pathCost (realCost c) r l r =
      pathCost CombGap.cost ((decoder e q hshift hp a).symm r)
        (l.map (decoder e q hshift hp a).symm) ((decoder e q hshift hp a).symm r) +
        2 * ∑ u, realPotential c u := by
  let d : V → V → ℝ := fun u v =>
    CombGap.cost ((decoder e q hshift hp a).symm u) ((decoder e q hshift hp a).symm v)
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    have hc := IsShiftedPrism.card_eq hshift
    simp only [Fintype.card_fin] at hc
    omega)
  obtain ⟨x, hx, _, hobj⟩ := CutObjectives.tour_point htour
  have hsymm : ∀ u v, realCost c u v = realCost c v u := fun u v => by
    unfold realCost
    rw [IsShiftedPrism.symm hshift]
  have hdsymm : ∀ u v, d u v = d v u := fun u v =>
    CombGap.symm _ _
  have hbase : pathCost d r l r =
      pathCost CombGap.cost ((decoder e q hshift hp a).symm r)
        (l.map (decoder e q hshift hp a).symm) ((decoder e q hshift hp a).symm r) := by
    have h := SAPrismGauge.pathCost_comap (decoder e q hshift hp a).symm
      CombGap.cost ((decoder e q hshift hp a).symm r)
      (l.map (decoder e q hshift hp a).symm) ((decoder e q hshift hp a).symm r)
    have hm : (l.map (decoder e q hshift hp a).symm).map
        (decoder e q hshift hp a) = l := by
      induction l with
      | nil => rfl
      | cons u l ih => simp [ih]
    simpa only [d, Equiv.symm_symm, Equiv.apply_symm_apply, hm] using h
  calc
    pathCost (realCost c) r l r = StandardSA.objective (realCost c) x := by
      simpa only [StandardSA.objective, FractionalCuts.objective] using
        (hobj (realCost c) hsymm).symm
    _ = StandardSA.objective d x + 2 * ∑ u, realPotential c u := by
      apply SAPrismGauge.objective_gauge hx (realPotential c)
      intro u v huv
      exact decoder_cost (a := a) e q hshift hp huv
    _ = pathCost d r l r + 2 * ∑ u, realPotential c u := by
      rw [show StandardSA.objective d x = pathCost d r l r by
        simpa only [StandardSA.objective, FractionalCuts.objective] using hobj d hdsymm]
    _ = _ := by rw [hbase]

/-- Recovery returns an optimal tour for each selected root of a shifted odd prism. -/
private theorem shifted_tour_spec {k : ℕ}
    (e' : V ≃ Fin (2 * k + 1) × Bool) (q' : V → ℚ)
    (hshift' : IsShiftedPrism e' q' c) (hp' : 3 ≤ 2 * k + 1) (hk : 1 ≤ k) :
    IsTour a (hiddenTour c a) ∧
    pathCost (realCost c) a (hiddenTour c a) a =
      4 * ((2 * k + 1 : ℕ) : ℝ) + 1 + 2 * ∑ u, realPotential c u ∧
    ∀ r l, IsTour r l →
      pathCost (realCost c) a (hiddenTour c a) a ≤ pathCost (realCost c) r l r := by
  let D := decoder e' q' hshift' hp' a
  obtain ⟨htour, hvalue, hminimum⟩ := PrismAlgorithm.tour_spec k hk
  have hpull : IsTour (D (0, false)) ((PrismAlgorithm.tour (2 * k)).map D) :=
    SAPrismGauge.isTour_comap D.symm htour
  have hroot : D (0, false) = a := decoder_root (a := a) e' q' hshift' hp'
  have hrootInv : D.symm a = (0, false) := by
    rw [← hroot]
    simp
  have hout : hiddenTour c a = (PrismAlgorithm.tour (2 * k)).map D :=
    by simp [hiddenTour, columnCount_eq e' q' hshift',
      recoveredPairs_length e' q' hshift' hp' a, D, decoder]
  have hvalid : IsTour a (hiddenTour c a) := by simpa [hroot, hout] using hpull
  have hformula := pathCost_formula (a := a) e' q' hshift' hp' hvalid
  have hcoords :
      (hiddenTour c a).map D.symm = PrismAlgorithm.tour (2 * k) := by
    rw [hout, List.map_map]
    simp
  have hexact : pathCost (realCost c) a (hiddenTour c a) a =
      4 * ((2 * k + 1 : ℕ) : ℝ) + 1 + 2 * ∑ u, realPotential c u := by
    rw [hformula]
    change pathCost CombGap.cost (D.symm a) ((hiddenTour c a).map D.symm) (D.symm a) +
      2 * ∑ u, realPotential c u = _
    rw [hrootInv, hcoords, hvalue]
  refine ⟨hvalid, hexact, ?_⟩
  intro r l hl
  have hlabeled : IsTour (D.symm r) (l.map D.symm) :=
    SAPrismGauge.isTour_comap D hl
  rw [hexact, pathCost_formula (a := a) e' q' hshift' hp' hl]
  have hmin := add_le_add_right (hminimum _ _ hlabeled) (2 * ∑ u, realPotential c u)
  rw [hvalue] at hmin
  exact hmin

end Recovery

/-- An accepted table gives a valid minimum tour from each root. -/
theorem hidden_tour_spec (c : V → V → ℚ) (hc : isOddPrism c = true) (a : V) :
    let p := Fintype.card V / 2
    IsTour a (hiddenTour c a) ∧
    pathCost (realCost c) a (hiddenTour c a) a =
      4 * (p : ℝ) + 1 + 2 * ∑ u, realPotential c u ∧
    ∀ r l, IsTour r l →
      pathCost (realCost c) a (hiddenTour c a) a ≤ pathCost (realCost c) r l r := by
  intro p
  obtain ⟨cols, hcols, hodd, e, q, hshift⟩ := (isOddPrism_eq_true_iff c).mp hc
  rcases hodd with ⟨k, hkcols⟩
  subst cols
  have hk : 1 ≤ k := by omega
  have hp : p = 2 * k + 1 := by
    have hcard := IsShiftedPrism.card_eq hshift
    simp only [Fintype.card_fin] at hcard
    dsimp only [p]
    omega
  have hs := shifted_tour_spec (a := a) e q hshift (by omega) hk
  simpa only [hp] using hs

/-- The standard level `t` value is exact below the hidden odd-set threshold. -/
theorem standard_value (c : V → V → ℚ) (hc : isOddPrism c = true) (t : ℕ)
    (ht : t < (Fintype.card V / 2 - 1) / 2) :
    let value := 4 * ((Fintype.card V / 2 : ℕ) : ℝ) + 2 * ∑ u, realPotential c u
    (∀ y : Finset (Edge V) → ℝ, Feasible t y →
      value ≤ StandardSA.objective (realCost c) (projection y)) ∧
    ∃ y : Finset (Edge V) → ℝ, Feasible t y ∧
      StandardSA.objective (realCost c) (projection y) = value := by
  intro value
  obtain ⟨cols, hcols, hodd, e, q, hshift⟩ := (isOddPrism_eq_true_iff c).mp hc
  rcases hodd with ⟨k, hkcols⟩
  subst cols
  have hp : Fintype.card V / 2 = 2 * k + 1 := by
    have hcard := IsShiftedPrism.card_eq hshift
    simp only [Fintype.card_fin] at hcard
    omega
  have ht' : t < k := by omega
  have hcardFin : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := by simp
  have hcost : ∀ u v, u ≠ v →
      realCost c u v = CombGap.cost (e u) (e v) +
        realPotential c u + realPotential c v := by
    intro u v huv
    unfold realCost realPotential
    rw [hshift u v huv, recoveredPotential_eq hshift (by simpa using hcols) u,
      recoveredPotential_eq hshift (by simpa using hcols) v]
    simp only [Rat.cast_add, baseCost_cast_eq]
  have hcost' : ∀ u v, u ≠ v →
      realCost c u v =
        @CombGap.cost (Fin (2 * k + 1)) (fun x y => LinearOrder.toDecidableEq x y)
          (e u) (e v) + realPotential c u + realPotential c v := by
    intro u v huv
    have h := hcost u v huv
    unfold CombGap.cost at h ⊢
    split_ifs at h ⊢ <;> assumption
  have hs := SAPrismGauge.standard_gap hcardFin ht' e (realPotential c) (realCost c) hcost'
  simpa only [value, Fintype.card_fin, hp] using hs

/-- Recognition supplies the exact tour and each lower-level standard value. -/
theorem recognized_complete (c : V → V → ℚ) (hc : isOddPrism c = true) (a : V) :
    (let p := Fintype.card V / 2;
      IsTour a (hiddenTour c a) ∧
      pathCost (realCost c) a (hiddenTour c a) a =
        4 * (p : ℝ) + 1 + 2 * ∑ u, realPotential c u ∧
      ∀ r l, IsTour r l →
        pathCost (realCost c) a (hiddenTour c a) a ≤ pathCost (realCost c) r l r) ∧
    ∀ t, t < (Fintype.card V / 2 - 1) / 2 →
      (let value := 4 * ((Fintype.card V / 2 : ℕ) : ℝ) + 2 * ∑ u, realPotential c u;
      (∀ y : Finset (Edge V) → ℝ, Feasible t y →
        value ≤ StandardSA.objective (realCost c) (projection y)) ∧
      ∃ y : Finset (Edge V) → ℝ, Feasible t y ∧
        StandardSA.objective (realCost c) (projection y) = value) := by
  exact ⟨hidden_tour_spec c hc a, fun t ht => standard_value c hc t ht⟩

#guard letI : LinearOrder (Fin 3 × Bool) :=
    LinearOrder.lift' (toLex : Fin 3 × Bool → Fin 3 ×ₗ Bool) toLex.injective;
  (hiddenTour (V := Fin 3 × Bool) baseCost (0, false)).length == 5

#print axioms hidden_tour_spec
#print axioms standard_value
#print axioms recognized_complete

end PrismHidden
