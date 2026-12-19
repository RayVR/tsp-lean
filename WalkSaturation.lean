import SharpWalks

/-!
# Equality at a worst metric

At the exact factor each edge of positive cost uses its full capacity.
Each member has minimum tour cost.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts TSPRealTours CutObjectives

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each member of an optimal list has the minimum tour cost.
Each edge with positive price uses its full budget. -/
theorem walk_saturation (hn : 3 ≤ Fintype.card V) (r : V)
    {x c : V → V → ℝ} (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    {t C : ℝ} (hmin : ∀ l, IsTour r l → t ≤ pathCost c r l r)
    {m : ℕ} (htight : C * objective c x ≤ m * t)
    (f : Fin m → V → V → ℕ) (hf : ∀ j u v, f j u v = f j v u)
    (hc : ∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (f j) g ∧ Even (railCut (f j) g))
    (hb : ∀ u v, ((∑ j, f j u v : ℕ) : ℝ) ≤ C * x u v) :
    (∀ j, objective c (fun u v => f j u v) = t) ∧
    ∀ u v, 0 < c u v → ((∑ j, f j u v : ℕ) : ℝ) = C * x u v := by
  let W := fun j u v => (f j u v : ℝ)
  let Y := fun u v => ∑ j, W j u v
  let Z := fun u v => C * x u v
  have hlo (j) : t ≤ objective c (W j) := by
    have hw : WalkPacking (W j) 1 1 :=
      ⟨fun _ => f j,fun _ => hf j,fun _ => hc j,fun u v => by simp [W]⟩
    obtain ⟨l,hl,hcost⟩ := hw.tours hn r
    exact (hmin (l 0) (hl 0)).trans (by simpa using hcost c hs hz ht)
  have hentry (u v) : Y u v * c u v ≤ Z u v * c u v := by
    have hnonneg : 0 ≤ c u v := by linarith [ht u v u,hz u,hs u v]
    exact mul_le_mul_of_nonneg_right (by simpa [Y,W,Z] using hb u v) hnonneg
  have hrow (u) : ∑ v, Y u v * c u v ≤ ∑ v, Z u v * c u v :=
    sum_le_sum fun v _ => hentry u v
  have hupper : objective Y c ≤ objective Z c :=
    mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ => hrow u)) (by norm_num)
  have hsum : (∑ j, objective c (W j)) = objective Y c := by
    unfold Y
    rw [objective_sum c univ W]
    exact sum_congr rfl fun _ _ => objective_comm _ _
  have h1 := sum_le_sum (s := univ) (fun j _ => hlo j)
  have h2 : objective Z c ≤ ∑ _j : Fin m, t := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold Z
    rw [objective_mul, objective_comm x c]
    exact htight
  constructor
  · have he := le_antisymm h1 (hsum.le.trans (hupper.trans h2))
    exact fun j => ((sum_eq_sum_iff_of_le (fun j _ => hlo j)).mp he j (mem_univ j)).symm
  intro u v hcpos
  have he := le_antisymm hupper (h2.trans (h1.trans hsum.le))
  unfold objective at he
  have hr := (sum_eq_sum_iff_of_le (fun i _ => hrow i)).mp
    (mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) he) u (mem_univ u)
  have hv := (sum_eq_sum_iff_of_le (fun j _ => hentry u j)).mp hr v (mem_univ v)
  simpa [Y,W,Z] using mul_right_cancel₀ hcpos.ne' hv

#print axioms walk_saturation

/-- At equality a positive edge with reduced weight a/b forces b to divide
the total budget. The list size need not be minimal. -/
theorem WalkPacking.dvd_of_tight (hn : 3 ≤ Fintype.card V) (r : V)
    {x c : V → V → ℝ} (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    {t : ℝ} (hmin : ∀ l, IsTour r l → t ≤ pathCost c r l r)
    {m C : ℕ} (htight : C * objective c x ≤ m * t) (hw : WalkPacking x m C)
    {u v : V} (hpos : 0 < c u v)
    {a b : ℕ} (hab : b.Coprime a) (he : (b : ℝ) * x u v = a) : b ∣ C := by
  obtain ⟨f,hf,hc,hb⟩ := hw
  have hu := (walk_saturation hn r hs hz ht hmin htight f hf hc hb).2 u v hpos
  apply hab.dvd_of_dvd_mul_right
  refine ⟨∑ j, f j u v, ?_⟩
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, Nat.cast_mul, hu, ← he]
  ring

#print axioms WalkPacking.dvd_of_tight

end RailBridge.Subdivision
