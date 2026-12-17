import CutFilter
import DirectedSystems

/-!
Directed sum-of-squares cut constraints bound invariant assignments.
-/

namespace DirectedGap

open Finset Localizing SubtourSquares

noncomputable section

private def crossWeight {V : Type} (x : V → Bool) (e : V × V) : ℝ :=
  if x e.1 = true ∧ x e.2 = false then 1 else 0

private theorem outMass_eq_sum {V : Type} [Fintype V] [DecidableEq V]
    (x : V → Bool) (r : V → V) :
    outMass x (hit r) = ∑ e : V × V, crossWeight x e * hit r e.1 e.2 := by
  unfold outMass crossWeight
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  split <;> simp_all

private theorem tuple_product_eq_moment {V : Type} [Fintype V] [DecidableEq V]
    {r : ℕ} (g : Fin r → V × V) (a : V → V) :
    (∏ i, hit a (g i).1 (g i).2) =
      pointMoments (hit a) (Finset.univ.image g) := by
  rw [hit_moment]
  by_cases h : ∀ i, a (g i).1 = (g i).2
  · simp [h, hit]
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    rw [if_neg]
    · exact prod_eq_zero (mem_univ i) (by simp [hit, hi])
    · intro hall
      exact hi (hall (g i) (mem_image.mpr ⟨i, mem_univ i, rfl⟩))

private theorem polynomial_cut_expansion {V : Type} [Fintype V] [DecidableEq V]
    (x : V → Bool) (p : Polynomial ℝ) :
    let T := Σ r : Fin (p.natDegree + 1), Fin r.1 → V × V
    ∃ U : T → Finset (V × V), ∃ y : T → ℝ,
      (∀ t, (U t).card ≤ p.natDegree) ∧
      ∀ a : V → V,
        p.eval (outMass x (hit a)) = ∑ t : T, y t * pointMoments (hit a) (U t) := by
  dsimp only
  let U : (Σ r : Fin (p.natDegree + 1), Fin r.1 → V × V) → Finset (V × V) :=
    fun t ↦ Finset.univ.image t.2
  let y : (Σ r : Fin (p.natDegree + 1), Fin r.1 → V × V) → ℝ :=
    fun t ↦ p.coeff t.1.1 * ∏ i, crossWeight x (t.2 i)
  refine ⟨U, y, ?_, ?_⟩
  · intro t
    exact card_image_le.trans ((card_univ.trans (Fintype.card_fin t.1.1)).le.trans
      (Nat.lt_succ_iff.mp t.1.2))
  · intro a
    rw [Polynomial.eval_eq_sum_range, outMass_eq_sum]
    rw [Fintype.sum_sigma]
    rw [← Fin.sum_univ_eq_sum_range
      (fun r ↦ p.coeff r * (∑ e : V × V, crossWeight x e * hit a e.1 e.2) ^ r)
      (p.natDegree + 1)]
    apply sum_congr rfl
    intro r hr
    rw [Fintype.sum_pow]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro g _
    dsimp only [y, U]
    rw [Finset.prod_mul_distrib]
    rw [tuple_product_eq_moment]
    ring

/-- Directed cut constraints bound the mass of assignments that miss a cut. -/
theorem directed_leakage {Ω V : Type} [Fintype V] [DecidableEq V]
    (R : Ω → V → V) (μ : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hnorm : μ 1 = 1)
    (hpos : ∀ f : Ω → ℝ, (∀ s, 0 ≤ f s) → 0 ≤ μ f)
    (d : ℕ) (h : DirectedSOS (d + 1) (arcMoment R μ (2 * (d + 1))))
    (x : V → Bool) (hx : ∃ u v, x u ≠ x v) :
    (2 * (d : ℝ) + 1) ^ 2 *
        μ (fun s ↦ if outMass x (hit (R s)) = 0 then 1 else 0) ≤
      (Fintype.card V : ℝ) + 1 := by
  let k : Ω → ℕ := fun s ↦
    ((Finset.univ : Finset V).filter fun u ↦ x u = true ∧ x (R s u) = false).card
  have hkval (s : Ω) : (k s : ℝ) = outMass x (hit (R s)) := by
    rw [outMass_hit]
    simp [k, Nat.cast_sum]
  have hk (s : Ω) : k s ≤ Fintype.card V := by
    exact card_filter_le _ _
  have hindicator :
      (fun s ↦ if outMass x (hit (R s)) = 0 then (1 : ℝ) else 0) =
        fun s ↦ if k s = 0 then 1 else 0 := by
    funext s
    rw [← hkval s]
    norm_num
  rw [hindicator]
  apply cut_filter μ hnorm hpos (Fintype.card V) d k hk
  intro p hp
  let T := Σ r : Fin (p.natDegree + 1), Fin r.1 → V × V
  obtain ⟨U, y, hU, hpoly⟩ := polynomial_cut_expansion x p
  have hdegree (t : T) : (U t).card ≤ d := (hU t).trans hp
  have hlocal := h.cuts x hx T U y hdegree
  have hcard (i j : T) : (U i ∪ U j).card ≤ 2 * (d + 1) := by
    calc
      (U i ∪ U j).card ≤ (U i).card + (U j).card := card_union_le _ _
      _ ≤ d + d := Nat.add_le_add (hdegree i) (hdegree j)
      _ ≤ 2 * (d + 1) := by omega
  have hcard' (i j : T) (e : V × V) :
      (insert e (U i ∪ U j)).card ≤ 2 * (d + 1) := by
    calc
      (insert e (U i ∪ U j)).card ≤ (U i ∪ U j).card + 1 := card_insert_le _ _
      _ ≤ (d + d) + 1 := Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add (hdegree i) (hdegree j))) 1
      _ ≤ 2 * (d + 1) := by omega
  have heq (i j : T) :
      outMass x (fun u v ↦ arcMoment R μ (2 * (d + 1)) (insert (u, v) (U i ∪ U j))) -
          arcMoment R μ (2 * (d + 1)) (U i ∪ U j) =
        μ (fun s ↦ pointMoments (hit (R s)) (U i ∪ U j) *
          (outMass x (hit (R s)) - 1)) := by
    have hins (u v : V) :
        arcMoment R μ (2 * (d + 1)) (insert (u, v) (U i ∪ U j)) =
          μ (fun s ↦ pointMoments (hit (R s)) (U i ∪ U j) * hit (R s) u v) := by
      rw [arcMoment, if_pos (hcard' i j (u, v))]
      apply congr_arg μ
      funext s
      rw [hit_insert]
      ring
    rw [show (fun u v ↦ arcMoment R μ (2 * (d + 1)) (insert (u, v) (U i ∪ U j))) =
        fun u v ↦ μ (fun s ↦ pointMoments (hit (R s)) (U i ∪ U j) * hit (R s) u v) by
          funext u v
          exact hins u v]
    rw [outMass_linear, arcMoment, if_pos (hcard i j), ← μ.map_sub]
    apply congr_arg μ
    funext s
    change
      pointMoments (hit (R s)) (U i ∪ U j) * outMass x (hit (R s)) -
          pointMoments (hit (R s)) (U i ∪ U j) = _
    ring
  rw [← show (∑ i : T, ∑ j : T, y i * y j *
      (outMass x (fun u v ↦ arcMoment R μ (2 * (d + 1)) (insert (u, v) (U i ∪ U j))) -
        arcMoment R μ (2 * (d + 1)) (U i ∪ U j))) =
    μ (fun s ↦ p.eval (k s : ℝ) ^ 2 * ((k s : ℝ) - 1)) by
      calc
        _ = ∑ i : T, ∑ j : T, y i * y j * μ (fun s ↦
            pointMoments (hit (R s)) (U i ∪ U j) * (outMass x (hit (R s)) - 1)) := by
              apply sum_congr rfl
              intro i _
              apply sum_congr rfl
              intro j _
              rw [heq i j]
        _ = μ (fun s ↦ (∑ i : T, y i * pointMoments (hit (R s)) (U i)) ^ 2 *
            (outMass x (hit (R s)) - 1)) := by
              rw [show (∑ i : T, ∑ j : T, y i * y j * μ (fun s ↦
                  pointMoments (hit (R s)) (U i ∪ U j) * (outMass x (hit (R s)) - 1))) =
                μ (∑ i : T, ∑ j : T, (y i * y j) • (fun s ↦
                  pointMoments (hit (R s)) (U i ∪ U j) *
                    (outMass x (hit (R s)) - 1))) by
                      simp only [map_sum, LinearMapClass.map_smul, smul_eq_mul]]
              apply congr_arg μ
              funext s
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              simp_rw [hit_union]
              rw [sq]
              rw [Finset.sum_mul_sum]
              rw [Finset.sum_mul]
              simp_rw [Finset.sum_mul]
              apply sum_congr rfl
              intro i _
              apply sum_congr rfl
              intro j _
              ring
        _ = _ := by
          apply congr_arg μ
          funext s
          rw [hkval s]
          have ha := hpoly (fun u ↦ R s u)
          exact congrArg
            (fun z : ℝ ↦ z ^ 2 * (outMass x (hit (R s)) - 1))
            (Eq.symm ha)]
  exact hlocal

#print axioms directed_leakage

end

end DirectedGap
