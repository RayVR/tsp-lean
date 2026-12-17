import RegularPaths
import PathConfigurations

/-!
# Regular paths as a path configuration
-/

namespace RegularPaths

open Finset FractionalCuts CutObjectives

noncomputable section

variable {k p : ℕ}

private def blocks (i : Fin k) : Finset (Finset (City k p)) :=
  univ.image fun j : Fin (p + 1) ↦ {(i, j)}

private def height (u : City k p) : ℝ :=
  (u.2.val : ℝ) / p

private theorem covered_blocks (i : Fin k) :
    covered (blocks (p := p) i) = univ.filter fun u : City k p ↦ u.1 = i := by
  ext u
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hu
    obtain ⟨A, hA, huA⟩ := mem_biUnion.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hA
    exact congrArg Prod.fst (mem_singleton.mp huA)
  · intro hui
    apply mem_biUnion.mpr
    refine ⟨{(i, u.2)}, ?_, ?_⟩
    · exact mem_image.mpr ⟨u.2, mem_univ _, rfl⟩
    · apply mem_singleton.mpr
      exact Prod.ext hui rfl

private theorem blocks_separated (i : Fin k) : Separated (blocks (p := p) i) := by
  intro A hA D hD hAD
  obtain ⟨a, _, rfl⟩ := mem_image.mp hA
  obtain ⟨d, _, rfl⟩ := mem_image.mp hD
  have had : a ≠ d := by
    intro h
    subst d
    exact hAD rfl
  simp [Finset.disjoint_left, had]

private theorem blocks_nonempty (i : Fin k) :
    ∀ A ∈ blocks (p := p) i, A.Nonempty := by
  intro A hA
  obtain ⟨j, _, rfl⟩ := mem_image.mp hA
  exact singleton_nonempty _

private theorem blocks_disjoint {i j : Fin k} (hij : i ≠ j) :
    Disjoint (covered (blocks (p := p) i)) (covered (blocks (p := p) j)) := by
  rw [covered_blocks, covered_blocks, disjoint_left]
  intro u hui huj
  exact hij ((mem_filter.mp hui).2.symm.trans (mem_filter.mp huj).2)

private theorem blocks_levels (i : Fin k) :
    ∃ e : Fin (p + 1) ≃ ↥(blocks (p := p) i),
      ∀ j, ∀ a ∈ (e j).val, height a = (j.val : ℝ) / p := by
  let f : Fin (p + 1) → ↥(blocks (p := p) i) :=
    fun j ↦ ⟨{(i, j)}, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hset : ({(i, a)} : Finset (City k p)) = {(i, b)} := congrArg Subtype.val hab
    simpa using hset
  have hsurj : Function.Surjective f := by
    intro A
    obtain ⟨j, _, hj⟩ := mem_image.mp A.property
    refine ⟨j, ?_⟩
    apply Subtype.ext
    exact hj
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨e, ?_⟩
  intro j a ha
  have he : (e j).val = {(i, j)} := rfl
  rw [he] at ha
  have haeq := mem_singleton.mp ha
  subst a
  rfl

/-- The regular-path metric is the price of a singleton path configuration. -/
theorem as_path {k p : ℕ} (hp : 1 ≤ p) :
    ∃ (B : Fin k → Finset (Finset (City k p))) (z : City k p → ℝ),
      PathConfiguration B (fun _ ↦ p) z ∧
      price (k := k) (p := p) =
        pathPrice B (fun _ ↦ 1 / (p : ℝ)) z := by
  let B : Fin k → Finset (Finset (City k p)) := blocks
  let z : City k p → ℝ := height
  refine ⟨B, z, ?_, ?_⟩
  · refine ⟨fun _ ↦ hp, fun i ↦ blocks_separated i,
      fun i ↦ blocks_nonempty i, ?_, fun i ↦ blocks_levels i, ?_⟩
    · intro i j hij
      exact blocks_disjoint hij
    · intro a hout
      have ha : a ∈ covered (B a.1) := by
        rw [show B a.1 = blocks a.1 from rfl, covered_blocks]
        simp
      exact (hout a.1 ha).elim
  · funext u v
    have hdelta :
        (∑ i : Fin k, delta (covered (B i)) u v) =
          if u.1 = v.1 then 0 else 2 := by
      simpa only [B, covered_blocks] using
        (fiber_delta_sum (fun q : City k p ↦ q.1) u v)
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    unfold price pathPrice
    dsimp [z, height]
    change |(u.2.val : ℝ) - v.2.val| / p +
        (if u.1 = v.1 then 0 else 2 / (p : ℝ)) =
      |(u.2.val : ℝ) / p - (v.2.val : ℝ) / p| +
        ∑ i : Fin k, (1 / (p : ℝ)) * delta (covered (B i)) u v
    rw [← sub_div, abs_div, abs_of_nonneg hp_nonneg, ← mul_sum, hdelta]
    split <;> field_simp

#print axioms as_path

end

end RegularPaths
