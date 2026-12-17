import DirectedSystems
import LayerCycle
import LayerMean

/-!
Layered cycle moments give directed sum-of-squares points.
-/

namespace DirectedGap

open Finset Localizing SubtourSquares

noncomputable section

private def HasExpansion {L : ℕ} (r : ℕ) (f : Finset (Fin L) → ℝ) : Prop :=
  ∃ terms : List (Finset (Fin L) × ℝ),
    (∀ t ∈ terms, t.1.card ≤ r) ∧
    ∀ S, f S = (terms.map fun t ↦ t.2 * if t.1 ⊆ S then 1 else 0).sum

private theorem HasExpansion.one {L : ℕ} :
    HasExpansion (L := L) 0 (fun _ ↦ 1) := by
  refine ⟨[(∅, 1)], ?_, ?_⟩
  · simp
  · intro S
    simp

private theorem list_expand_mul {L : ℕ} (terms : List (Finset (Fin L) × ℝ))
    (S : Finset (Fin L)) (i : Fin L) (a b : ℝ) :
    (terms.map (fun t ↦ t.2 * if t.1 ⊆ S then 1 else 0)).sum *
        (if i ∈ S then b else a) =
      ((terms.flatMap fun t ↦ [(t.1, t.2 * a), (insert i t.1, t.2 * (b - a))]).map
        (fun t ↦ t.2 * if t.1 ⊆ S then 1 else 0)).sum := by
  induction terms with
  | nil => simp
  | cons t terms ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        add_mul]
      rw [ih]
      by_cases hi : i ∈ S <;> by_cases hA : t.1 ⊆ S
      · have hAi : insert i t.1 ⊆ S := insert_subset hi hA
        simp [hi, hA, hAi]
        ring
      · have hAi : ¬ insert i t.1 ⊆ S := by
          intro h
          exact hA (subset_insert i t.1 |>.trans h)
        simp [hi, hA, hAi]
      · have hAi : ¬ insert i t.1 ⊆ S := by
          intro h
          exact hi (h (mem_insert_self i t.1))
        simp [hi, hA, hAi]
      · have hAi : ¬ insert i t.1 ⊆ S := by
          intro h
          exact hi (h (mem_insert_self i t.1))
        simp [hi, hA, hAi]

private theorem HasExpansion.mul_membership {L r : ℕ} {f : Finset (Fin L) → ℝ}
    (hf : HasExpansion r f) (i : Fin L) (a b : ℝ) :
    HasExpansion (r + 1) (fun S ↦ f S * (if i ∈ S then b else a)) := by
  obtain ⟨terms, hcard, hterms⟩ := hf
  let next := terms.flatMap fun t ↦ [(t.1, t.2 * a), (insert i t.1, t.2 * (b - a))]
  refine ⟨next, ?_, ?_⟩
  · intro t ht
    simp only [next, List.mem_flatMap, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at ht
    obtain ⟨s, hs, rfl | rfl⟩ := ht
    · exact (hcard s hs).trans (Nat.le_add_right _ _)
    · exact (card_insert_le i s.1).trans (Nat.add_le_add_right (hcard s hs) 1)
  · intro S
    change f S * (if i ∈ S then b else a) = _
    rw [hterms S]
    exact list_expand_mul terms S i a b

private theorem hit_depends_on_layer {E : Type} [DecidableEq E] {L : ℕ} [NeZero L]
    (σ π : Equiv.Perm E) (S : Finset (Fin L)) (u v : E × Fin L) :
    hit (layered σ π S) u v =
      if u.2 ∈ S then hit (layered σ π {u.2}) u v else hit (layered σ π ∅) u v := by
  simp only [hit, layered]
  by_cases hu : u.2 ∈ S <;> simp [hu]

private theorem pointMoments_expansion {E : Type} [DecidableEq E] {L : ℕ} [NeZero L]
    (σ π : Equiv.Perm E) (U : Finset ((E × Fin L) × (E × Fin L))) :
    HasExpansion U.card (fun S ↦ pointMoments (hit (layered σ π S)) U) := by
  induction U using Finset.induction_on with
  | empty => simpa [pointMoments] using (HasExpansion.one (L := L))
  | @insert e U he ih =>
      rw [card_insert_of_not_mem he]
      have h := ih.mul_membership e.1.2
        (hit (layered σ π ∅) e.1 e.2) (hit (layered σ π {e.1.2}) e.1 e.2)
      convert h using 1
      funext S
      rw [pointMoments, prod_insert he, hit_depends_on_layer]
      simp only [pointMoments]
      ring

private theorem layerMean_sum_fintype {L m : ℕ} {I : Type} [Fintype I]
    (f : I → Finset (Fin L) → ℝ) :
    layerMean L m (fun S ↦ ∑ i, f i S) = ∑ i, layerMean L m (f i) := by
  unfold layerMean
  rw [sum_comm]
  simp_rw [sum_div]

private theorem terms_layer_poly {L r : ℕ} (terms : List (Finset (Fin L) × ℝ))
    (hcard : ∀ t ∈ terms, t.1.card ≤ r) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧ ∀ m ≤ L,
      p.eval (m : ℝ) = layerMean L m
        (fun S ↦ (terms.map fun t ↦ t.2 * if t.1 ⊆ S then 1 else 0).sum) := by
  induction terms with
  | nil =>
      refine ⟨0, by simp, ?_⟩
      intro m hm
      simp
  | cons t terms ih =>
      have ht : t.1.card ≤ r := hcard t (by simp)
      have htail : ∀ s ∈ terms, s.1.card ≤ r := by
        intro s hs
        exact hcard s (by simp [hs])
      obtain ⟨p, hp, heval⟩ := layer_mean_poly t.1
      obtain ⟨q, hq, hqeval⟩ := ih htail
      refine ⟨t.2 • p + q, (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_smul_le _ _).trans (hp.trans ht)) hq), ?_⟩
      intro m hm
      rw [Polynomial.eval_add, Polynomial.eval_smul, heval m hm, hqeval m hm]
      simp only [List.map_cons, List.sum_cons]
      rw [layerMean_sum, layerMean_smul]
      simp [smul_eq_mul]

private theorem expansion_layer_poly {L r : ℕ} {f : Finset (Fin L) → ℝ}
    (hf : HasExpansion r f) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧ ∀ m ≤ L,
      p.eval (m : ℝ) = layerMean L m f := by
  obtain ⟨terms, hcard, hterms⟩ := hf
  obtain ⟨p, hp, heval⟩ := terms_layer_poly terms hcard
  refine ⟨p, hp, ?_⟩
  intro m hm
  rw [heval m hm]
  congr 1
  funext S
  exact (hterms S).symm

private theorem pointMoments_layer_poly {E : Type} [DecidableEq E] {L : ℕ} [NeZero L]
    (σ π : Equiv.Perm E) (U : Finset ((E × Fin L) × (E × Fin L))) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ U.card ∧ ∀ m ≤ L,
      p.eval (m : ℝ) = layerMean L m (fun S ↦ pointMoments (hit (layered σ π S)) U) :=
  expansion_layer_poly (pointMoments_expansion σ π U)

/-- Layered cycle moments satisfy the directed sum-of-squares system. -/
theorem layered_directedSOS {E : Type} [Fintype E] [DecidableEq E]
    {L d : ℕ} [NeZero L] (hL : 2 ≤ L) (hd : 1 ≤ d)
    (σ π : Equiv.Perm E) (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ)
    (hnorm : μ 1 = 1)
    (hpos : ∀ f : Finset (Fin L) → ℝ, (∀ S, 0 ≤ f S) → 0 ≤ μ f)
    (hcut : ∀ (x : E × Fin L → Bool), (∃ u v, x u ≠ x v) →
      ∀ f : Finset (Fin L) → ℝ,
        (∃ p : Polynomial ℝ, p.natDegree ≤ d - 1 ∧ ∀ m ≤ L,
          p.eval (m : ℝ) = layerMean L m f) →
        0 ≤ μ (fun S ↦ f S ^ 2 * (outMass x (hit (layered σ π S)) - 1))) :
    DirectedSOS d (arcMoment (fun S ↦ layered σ π S) μ (2 * d)) := by
  let R : Finset (Fin L) → (E × Fin L) → (E × Fin L) := fun S ↦ layered σ π S
  have hmoment {U : Finset ((E × Fin L) × (E × Fin L))} (hU : U.card ≤ 2 * d) :
      arcMoment R μ (2 * d) U = μ (fun S ↦ pointMoments (hit (R S)) U) := by
    simp [arcMoment, hU]
  have hpsd : PSD d (arcMoment R μ (2 * d)) := by
    intro T _ A y hA
    have hcard (i j : T) : (A i ∪ A j).card ≤ 2 * d := by
      calc
        (A i ∪ A j).card ≤ (A i).card + (A j).card := card_union_le _ _
        _ ≤ d + d := Nat.add_le_add (hA i) (hA j)
        _ = 2 * d := by omega
    simp_rw [hmoment (hcard _ _)]
    have heq :
        (∑ i : T, ∑ j : T, y i * y j * μ (fun S ↦ pointMoments (hit (R S)) (A i ∪ A j))) =
          μ (fun S ↦ (∑ i : T, y i * pointMoments (hit (R S)) (A i)) ^ 2) := by
      calc
        _ = μ (∑ i : T, ∑ j : T,
            (y i * y j) • (fun S ↦ pointMoments (hit (R S)) (A i ∪ A j))) := by
              simp only [map_sum, LinearMapClass.map_smul, smul_eq_mul]
        _ = μ (fun S ↦ ∑ i : T, ∑ j : T,
            (y i * y j) * pointMoments (hit (R S)) (A i ∪ A j)) := by
              apply congr_arg μ
              funext S
              simp
        _ = _ := by
          apply congr_arg μ
          funext S
          simp_rw [hit_union]
          rw [sq]
          symm
          calc
            (∑ i : T, y i * pointMoments (hit (R S)) (A i)) *
                ∑ j : T, y j * pointMoments (hit (R S)) (A j) =
              ∑ i : T, (y i * pointMoments (hit (R S)) (A i)) *
                ∑ j : T, y j * pointMoments (hit (R S)) (A j) := by rw [sum_mul]
            _ = ∑ i : T, ∑ j : T,
                (y i * pointMoments (hit (R S)) (A i)) *
                  (y j * pointMoments (hit (R S)) (A j)) := by
                    apply sum_congr rfl
                    intro i _
                    rw [mul_sum]
            _ = _ := by
              apply sum_congr rfl
              intro i _
              apply sum_congr rfl
              intro j _
              ring
    rw [heq]
    exact hpos _ fun S ↦ sq_nonneg _
  have hquad (T : Type) [Fintype T]
      (A : T → Finset ((E × Fin L) × (E × Fin L))) (y : T → ℝ)
      (g : Finset (Fin L) → ℝ) :
      (∑ i : T, ∑ j : T, y i * y j *
          μ (fun S ↦ g S * pointMoments (hit (R S)) (A i ∪ A j))) =
        μ (fun S ↦ g S * (∑ i : T, y i * pointMoments (hit (R S)) (A i)) ^ 2) := by
    calc
      _ = μ (∑ i : T, ∑ j : T, (y i * y j) •
          (fun S ↦ g S * pointMoments (hit (R S)) (A i ∪ A j))) := by
            simp only [map_sum, LinearMapClass.map_smul, smul_eq_mul]
      _ = _ := by
        apply congr_arg μ
        funext S
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [hit_union]
        rw [sq]
        symm
        calc
          g S * ((∑ i : T, y i * pointMoments (hit (R S)) (A i)) *
              ∑ j : T, y j * pointMoments (hit (R S)) (A j)) =
            g S * ∑ i : T, ∑ j : T,
              (y i * pointMoments (hit (R S)) (A i)) *
                (y j * pointMoments (hit (R S)) (A j)) := by
                  congr 1
                  rw [sum_mul]
                  apply sum_congr rfl
                  intro i _
                  rw [mul_sum]
          _ = ∑ i : T, ∑ j : T, g S *
              ((y i * pointMoments (hit (R S)) (A i)) *
                (y j * pointMoments (hit (R S)) (A j))) := by
                  rw [mul_sum]
                  apply sum_congr rfl
                  intro i _
                  rw [mul_sum]
          _ = _ := by
            apply sum_congr rfl
            intro i _
            apply sum_congr rfl
            intro j _
            ring
  refine ⟨?_, ?_, hpsd, ?_, ?_, ?_, ?_⟩
  · simp [arcMoment, R, pointMoments]
    simpa using hnorm
  · intro U hU
    simp [arcMoment, Nat.not_le_of_lt hU]
  · intro e T _ A y hA
    have hcard (i j : T) : (insert e (A i ∪ A j)).card ≤ 2 * d := by
      calc
        (insert e (A i ∪ A j)).card ≤ (A i).card + (A j).card + 1 := by
          exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1)
        _ ≤ (d - 1) + (d - 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add (hA i) (hA j)) 1
        _ ≤ 2 * d := by omega
    have heq (i j : T) : arcMoment R μ (2 * d) (insert e (A i ∪ A j)) =
        μ (fun S ↦ hit (R S) e.1 e.2 * pointMoments (hit (R S)) (A i ∪ A j)) := by
      rw [hmoment (hcard i j)]
      apply congr_arg μ
      funext S
      rw [hit_insert]
    rw [show (∑ i : T, ∑ j : T, y i * y j *
        arcMoment R μ (2 * d) (insert e (A i ∪ A j))) =
      ∑ i : T, ∑ j : T, y i * y j * μ (fun S ↦
        hit (R S) e.1 e.2 * pointMoments (hit (R S)) (A i ∪ A j)) by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          rw [heq i j]]
    rw [hquad T A y (fun S ↦ hit (R S) e.1 e.2)]
    apply hpos
    intro S
    apply mul_nonneg
    · unfold hit
      split <;> norm_num
    · exact sq_nonneg _
  · intro e T _ A y hA
    have hcard (i j : T) : (A i ∪ A j).card ≤ 2 * d := by
      calc
        (A i ∪ A j).card ≤ (A i).card + (A j).card := card_union_le _ _
        _ ≤ (d - 1) + (d - 1) := Nat.add_le_add (hA i) (hA j)
        _ ≤ 2 * d := by omega
    have hcard' (i j : T) : (insert e (A i ∪ A j)).card ≤ 2 * d := by
      calc
        (insert e (A i ∪ A j)).card ≤ (A i).card + (A j).card + 1 := by
          exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1)
        _ ≤ (d - 1) + (d - 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add (hA i) (hA j)) 1
        _ ≤ 2 * d := by omega
    have heq (i j : T) :
        arcMoment R μ (2 * d) (A i ∪ A j) -
            arcMoment R μ (2 * d) (insert e (A i ∪ A j)) =
          μ (fun S ↦ (1 - hit (R S) e.1 e.2) *
            pointMoments (hit (R S)) (A i ∪ A j)) := by
      rw [hmoment (hcard i j), hmoment (hcard' i j), ← μ.map_sub]
      apply congr_arg μ
      funext S
      change pointMoments (hit (R S)) (A i ∪ A j) -
        pointMoments (hit (R S)) (insert e (A i ∪ A j)) = _
      rw [hit_insert]
      ring
    rw [show (∑ i : T, ∑ j : T, y i * y j *
        (arcMoment R μ (2 * d) (A i ∪ A j) -
          arcMoment R μ (2 * d) (insert e (A i ∪ A j)))) =
      ∑ i : T, ∑ j : T, y i * y j * μ (fun S ↦
        (1 - hit (R S) e.1 e.2) * pointMoments (hit (R S)) (A i ∪ A j)) by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          rw [heq i j]]
    rw [hquad T A y (fun S ↦ 1 - hit (R S) e.1 e.2)]
    apply hpos
    intro S
    apply mul_nonneg
    · unfold hit
      split <;> norm_num
    · exact sq_nonneg _
  · intro U hU u
    have hU' : U.card ≤ 2 * d := hU.trans (by omega)
    have hins (v : E × Fin L) : (insert (u, v) U).card ≤ 2 * d :=
      (card_insert_le _ _).trans (by omega)
    have heq (v : E × Fin L) :
        arcMoment R μ (2 * d) (insert (u, v) U) =
          μ (fun S ↦ hit (R S) u v * pointMoments (hit (R S)) U) := by
      rw [hmoment (hins v)]
      apply congr_arg μ
      funext S
      rw [hit_insert]
    have heqIn (v : E × Fin L) :
        arcMoment R μ (2 * d) (insert (v, u) U) =
          μ (fun S ↦ hit (R S) v u * pointMoments (hit (R S)) U) := by
      rw [hmoment ((card_insert_le _ _).trans (by omega))]
      apply congr_arg μ
      funext S
      rw [hit_insert]
    refine ⟨?_, ?_, ?_⟩
    · rw [heq u]
      have hz : (fun S ↦ hit (R S) u u * pointMoments (hit (R S)) U) = 0 := by
        funext S
        rw [show hit (R S) u u = 0 by simp [hit, R, layered_ne_self hL σ π S u]]
        simp
      rw [hz, map_zero]
    · rw [show (∑ v, arcMoment R μ (2 * d) (insert (u, v) U)) =
        ∑ v, μ (fun S ↦ hit (R S) u v * pointMoments (hit (R S)) U) by
          apply sum_congr rfl
          intro v _
          rw [heq v]]
      rw [← map_sum, hmoment hU']
      apply congr_arg μ
      funext S
      rw [Finset.sum_apply, ← Finset.sum_mul, hit_out]
      simp
    · rw [show (∑ v, arcMoment R μ (2 * d) (insert (v, u) U)) =
        ∑ v, μ (fun S ↦ hit (R S) v u * pointMoments (hit (R S)) U) by
          apply sum_congr rfl
          intro v _
          rw [heqIn v]]
      rw [← map_sum, hmoment hU']
      apply congr_arg μ
      funext S
      rw [Finset.sum_apply, ← Finset.sum_mul,
        hit_in _ (layered_bijective σ π S)]
      simp
  · intro x hx T _ A y hA
    have hcard (i j : T) : (A i ∪ A j).card ≤ 2 * d := by
      calc
        (A i ∪ A j).card ≤ (A i).card + (A j).card := card_union_le _ _
        _ ≤ (d - 1) + (d - 1) := Nat.add_le_add (hA i) (hA j)
        _ ≤ 2 * d := by omega
    have hcard' (i j : T) (e : (E × Fin L) × (E × Fin L)) :
        (insert e (A i ∪ A j)).card ≤ 2 * d := by
      calc
        (insert e (A i ∪ A j)).card ≤ (A i).card + (A j).card + 1 := by
          exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1)
        _ ≤ (d - 1) + (d - 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add (hA i) (hA j)) 1
        _ ≤ 2 * d := by omega
    have heq (i j : T) :
        outMass x (fun u v ↦ arcMoment R μ (2 * d) (insert (u, v) (A i ∪ A j))) -
            arcMoment R μ (2 * d) (A i ∪ A j) =
          μ (fun S ↦ pointMoments (hit (R S)) (A i ∪ A j) *
            (outMass x (hit (R S)) - 1)) := by
      let q : Finset (Fin L) → ℝ := fun S ↦ pointMoments (hit (R S)) (A i ∪ A j)
      have hins (u v : E × Fin L) :
          arcMoment R μ (2 * d) (insert (u, v) (A i ∪ A j)) =
            μ (fun S ↦ q S * hit (R S) u v) := by
        rw [hmoment (hcard' i j (u, v))]
        apply congr_arg μ
        funext S
        rw [hit_insert]
        ring
      rw [show (fun u v ↦ arcMoment R μ (2 * d) (insert (u, v) (A i ∪ A j))) =
          fun u v ↦ μ (fun S ↦ q S * hit (R S) u v) by
            funext u v
            exact hins u v]
      rw [outMass_linear, hmoment (hcard i j), ← μ.map_sub]
      apply congr_arg μ
      funext S
      change q S * outMass x (hit (R S)) - q S = _
      dsimp only [q]
      ring
    rw [show (∑ i : T, ∑ j : T, y i * y j *
        (outMass x (fun u v ↦ arcMoment R μ (2 * d) (insert (u, v) (A i ∪ A j))) -
          arcMoment R μ (2 * d) (A i ∪ A j))) =
      ∑ i : T, ∑ j : T, y i * y j * μ (fun S ↦
        (outMass x (hit (R S)) - 1) * pointMoments (hit (R S)) (A i ∪ A j)) by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          rw [heq i j]
          congr 2
          funext S
          ring]
    rw [hquad T A y (fun S ↦ outMass x (hit (R S)) - 1)]
    let f : Finset (Fin L) → ℝ :=
      fun S ↦ ∑ i : T, y i * pointMoments (hit (R S)) (A i)
    have hfpoly : ∃ p : Polynomial ℝ, p.natDegree ≤ d - 1 ∧ ∀ m ≤ L,
        p.eval (m : ℝ) = layerMean L m f := by
      choose p hp heval using fun i : T ↦ pointMoments_layer_poly σ π (A i)
      let q : Polynomial ℝ := ∑ i : T, y i • p i
      refine ⟨q, ?_, ?_⟩
      · simpa [q] using Polynomial.natDegree_sum_le_of_forall_le
          (s := (Finset.univ : Finset T)) (fun i ↦ y i • p i)
          (fun i _ ↦ (Polynomial.natDegree_smul_le _ _).trans ((hp i).trans (hA i)))
      · intro m hm
        change (Polynomial.evalRingHom (m : ℝ)) (∑ i : T, y i • p i) = _
        rw [map_sum]
        simp only [Polynomial.coe_evalRingHom]
        simp_rw [Polynomial.eval_smul]
        simp only [smul_eq_mul]
        simp_rw [heval _ m hm]
        have hscaled (i : T) : y i * layerMean L m
            (fun S ↦ pointMoments (hit (layered σ π S)) (A i)) =
            layerMean L m (fun S ↦ y i * pointMoments (hit (layered σ π S)) (A i)) :=
          (layerMean_smul L m (y i) _).symm
        simp_rw [hscaled]
        rw [← layerMean_sum_fintype]
    simpa [f, mul_comm] using hcut x hx f hfpoly

#print axioms layered_directedSOS

end

end DirectedGap
