import FacetCertificate

/-!
# Relabeled facet certificates

One certificate covers the full orbit of a facet.
-/

namespace FractionalCuts

open Finset

noncomputable section

variable {V W : Type} [Fintype V] [Fintype W]

omit [Fintype V] [Fintype W] in
private theorem tripleMass_relabel (e : W ≃ V) (U : V → V → V → ℝ)
    (S : Finset W) :
    tripleMass (fun i j k ↦ U (e i) (e j) (e k)) S =
      tripleMass U (S.map e.toEmbedding) := by
  unfold tripleMass
  simp only [sum_map, Function.Embedding.coeFn_mk, Equiv.coe_toEmbedding]

private theorem used_relabel (e : W ≃ V) (U : V → V → V → ℝ)
    (i j : W) :
    used (fun a b d ↦ U (e a) (e b) (e d)) i j = used U (e i) (e j) := by
  unfold used
  exact Equiv.sum_comp e fun d ↦ U (e i) (e j) d

/-- Each change of labels preserves the triple constraints. -/
theorem TripleWeights.relabel {U : V → V → V → ℝ}
    (hu : TripleWeights U) (e : W ≃ V) :
    TripleWeights (fun i j k ↦ U (e i) (e j) (e k)) := by
  let U' : W → W → W → ℝ := fun i j k ↦ U (e i) (e j) (e k)
  have hmapProper (S : Finset W) (hS : S ≠ univ) :
      S.map e.toEmbedding ≠ univ := by
    intro h
    apply hS
    apply eq_univ_of_forall
    intro i
    have hi : e i ∈ S.map e.toEmbedding := by simp [h]
    simpa [Finset.mem_map_equiv] using hi
  refine ⟨fun i j k ↦ hu.nonneg (e i) (e j) (e k),
    fun i j k ↦ hu.arms (e i) (e j) (e k),
    fun i j k ↦ hu.centers (e i) (e j) (e k),
    fun i j ↦ hu.diag (e i) (e j), ?_, ?_⟩
  · intro i
    change ∑ j, used U' i j = 2
    simp_rw [U', used_relabel e U]
    rw [Equiv.sum_comp e]
    exact hu.degree (e i)
  · intro S hcard hproper
    rw [show tripleMass U' S = tripleMass U (S.map e.toEmbedding) by
      exact tripleMass_relabel e U S]
    simpa using hu.sparse (S.map e.toEmbedding) (by simpa using hcard)
      (hmapProper S hproper)

#print axioms TripleWeights.relabel

end
end FractionalCuts

namespace FacetCertificate

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] {n : ℕ}

/-- A checked catalog row applies to all permutations of its vertices. -/
theorem bound_relabel {U : V → V → V → ℝ}
    (hu : TripleWeights U) (e : Fin n ≃ V)
    (w : Witness (Fin n)) (row : Row (Fin n))
    (hw : w.Valid) (hc : Corresponds w row) :
    (row.rhs : ℝ) + row.slackNumerator / row.slackDenominator ≤
      objective (fun i j ↦ (row.coefficient i j : ℝ))
        (fun i j ↦ used U (e i) (e j)) := by
  let U' : Fin n → Fin n → Fin n → ℝ := fun i j k ↦ U (e i) (e j) (e k)
  have hU' : TripleWeights U' := hu.relabel e
  have hbound := bound hU' w row hw hc
  have hused : used U' = fun i j ↦ used U (e i) (e j) := by
    funext i j
    exact FractionalCuts.used_relabel e U i j
  rwa [hused] at hbound

#print axioms bound_relabel

end
end FacetCertificate
