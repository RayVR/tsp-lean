import CheckedWitness

namespace ModelCut
open CheckedWitness TSPRealTours SelectedCutTours

variable {n w : ℕ}

/-- A proposal contains no costs. Each potential has the same width as a cost. -/
structure Proposal (n w : ℕ) where
  side : Fin n → Bool
  outlier : Fin n → Bool
  potential : Fin n → BitVec w

/-- Compare the cost with the sum of the potentials. Use a strict lower bound across the cut. -/
def verify (c : Fin n → Fin n → BitVec w) (p : Proposal n w) : Bool :=
  decide (∀ i j, c i j = c j i ∧
    (i ≠ j → p.outlier i = false → p.outlier j = false →
      ((c i j).toNat ≤ (p.potential i).toNat + (p.potential j).toNat ↔
        p.side i = p.side j)))

/-- The bias for each cost is two times the bias for each potential. -/
def source (c : Fin n → Fin n → BitVec w) (bias : ℕ) (i j : Fin n) : ℚ :=
  ((c i j).toNat : ℚ) - 2 * bias

theorem valid {c : Fin n → Fin n → BitVec w} {p : Proposal n w}
    (h : verify c p = true) (bias : ℕ) :
    ValidCut ⟨source c bias, p.side, p.outlier, none, none⟩ := by
  simp only [verify, decide_eq_true_eq] at h
  refine ⟨fun i j => by simp [source, (h i j).1], ?_⟩
  intro a b x y ha hx hb hy da db dx dy hax hby
  change p.side a = false at ha
  change p.side x = false at hx
  change p.side b = true at hb
  change p.side y = true at hy
  have hab : p.side a ≠ p.side b := by simp [ha, hb]
  have hxy : p.side x ≠ p.side y := by simp [hx, hy]
  have h₁ := ((h a x).2 hax da dx).mpr (ha.trans hx.symm)
  have h₂ := ((h b y).2 hby db dy).mpr (hb.trans hy.symm)
  have h₃ := not_le.mp (mt ((h a b).2 (ne_of_apply_ne _ hab) da db).mp hab)
  have h₄ := not_le.mp (mt ((h x y).2 (ne_of_apply_ne _ hxy) dx dy).mp hxy)
  have gap : (c a x).toNat + (c b y).toNat < (c a b).toNat + (c x y).toNat := by omega
  dsimp only [source]
  have : ((c a x).toNat : ℚ) + (c b y).toNat < (c a b).toNat + (c x y).toNat :=
    by exact_mod_cast gap
  linarith only [this]

/-- Apply all accepted cuts to the same tour. -/
def retain (c : Fin n → Fin n → BitVec w) (ps : List (Proposal n w))
    (r : Fin n) (l : List (Fin n)) : Bool :=
  (ps.filter (verify c)).all fun p =>
    decide (crossing p.side r l r ≤ 2 * (dirtySet p.outlier).card + 2)

/-- The filter keeps each optimum for all models. -/
theorem preserves (model : (Fin n → Fin n → BitVec w) → List (Proposal n w))
    (c : Fin n → Fin n → BitVec w) (bias : ℕ)
    (r : Fin n) (l : List (Fin n)) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost (realCost (source c bias)) r l r ≤
      pathCost (realCost (source c bias)) r l' r) :
    retain c (model c) r l = true := by
  apply List.all_eq_true.mpr
  intro p hp
  exact decide_eq_true (crossing_bound_of_valid _ (valid (List.mem_filter.mp hp).2 bias) r l ht ho)

#print axioms preserves

end ModelCut
