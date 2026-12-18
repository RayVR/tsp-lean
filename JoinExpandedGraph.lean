import JoinExpandedCut
import JoinLift

/-!
# Port numbers and degrees in the expanded graph

A bijection assigns one number to each incidence at a base vertex.
The degree equation counts the internal edges and the external edges.
-/

namespace RailBridge.Join

open Finset

noncomputable section

theorem expansion_loopless {V E : Type} {k : ℕ} (g : E → V × V)
    (hg : ∀ e, (g e).1 ≠ (g e).2) (t : E → Fin k × Fin k)
    (W D : V → Type) (d : ∀ v, D v → W v × W v)
    (hd : ∀ v e, (d v e).1 ≠ (d v e).2) (a : ∀ v, Fin k → W v) :
    ∀ e, (expansion g t W D d a e).1 ≠ (expansion g t W D d a e).2 := by
  rintro (e | ⟨v, e⟩) h
  · exact hg e (congrArg Sigma.fst h)
  · apply hd v e
    have he := (Sigma.ext_iff.mp h).2
    rw [heq_eq_eq] at he
    exact he

theorem expansion_boundary {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {k : ℕ} (hk : 0 < k)
    (g : E → V × V) (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hbase : ∀ y : V → Bool, PathSubtour.Nonconstant y → k ≤ boundary g y)
    (t : E → Fin k × Fin k)
    (hports : ∀ v (q : Fin k → ℕ),
      (∑ e, ((if (g e).1 = v then q (t e).1 else 0) +
        (if (g e).2 = v then q (t e).2 else 0))) = ∑ p, q p)
    (W D : V → Type) [∀ v, Fintype (W v)] [∀ v, Fintype (D v)]
    (d : ∀ v, D v → W v × W v) (a : ∀ v, Fin k → W v)
    (hlocal : ∀ v (s : W v → Bool), PathSubtour.Nonconstant s → ∀ y : Bool,
      k ≤ boundary (d v) s + ∑ p, jump (s (a v p)) y) :
    ∀ f : (Σ v, W v) → Bool, PathSubtour.Nonconstant f →
      k ≤ boundary (expansion g t W D d a) f := by
  intro f hf
  have h := expanded_cut hk g hg hbase t hports W D d a hlocal f hf
  simpa only [boundary, Fintype.sum_sum_type, Fintype.sum_sigma,
    expansion, external, Sum.elim_inl, Sum.elim_inr, add_comm] using h

theorem expansion_degree {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → V × V) (t : E → Fin k × Fin k)
    (hports : ∀ v (q : Fin k → ℕ),
      (∑ e, ((if (g e).1 = v then q (t e).1 else 0) +
        (if (g e).2 = v then q (t e).2 else 0))) = ∑ p, q p)
    (W D : V → Type) [∀ v, Fintype (W v)] [∀ v, Fintype (D v)]
    (d : ∀ v, D v → W v × W v) (a : ∀ v, Fin k → W v)
    (hlocal : ∀ v (q : W v → ℕ),
      (∑ e, (q (d v e).1 + q (d v e).2)) + ∑ p, q (a v p) =
        k * ∑ x, q x) :
    ∀ q : (Σ v, W v) → ℕ,
      (∑ e, (q (expansion g t W D d a e).1 +
        q (expansion g t W D d a e).2)) = k * ∑ x, q x := by
  classical
  intro q
  have hext :
      (∑ e, (q ⟨(g e).1, a (g e).1 (t e).1⟩ +
        q ⟨(g e).2, a (g e).2 (t e).2⟩)) =
        ∑ v, ∑ p, q ⟨v, a v p⟩ := by
    calc
      _ = ∑ v, ∑ e,
          ((if (g e).1 = v then q ⟨v, a v (t e).1⟩ else 0) +
            (if (g e).2 = v then q ⟨v, a v (t e).2⟩ else 0)) := by
          rw [sum_comm]
          apply sum_congr rfl
          intro e _
          simp only [eq_comm]
          rw [sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']
      _ = ∑ v, ∑ p, q ⟨v, a v p⟩ := by
          apply sum_congr rfl
          intro v _
          exact hports v (fun p ↦ q ⟨v, a v p⟩)
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, expansion, external,
    Sum.elim_inl, Sum.elim_inr]
  rw [hext]
  calc
    (∑ v, ∑ p, q ⟨v, a v p⟩) +
        ∑ v, ∑ e, (q ⟨v, (d v e).1⟩ + q ⟨v, (d v e).2⟩) =
        ∑ v, ((∑ e, (q ⟨v, (d v e).1⟩ + q ⟨v, (d v e).2⟩)) +
          ∑ p, q ⟨v, a v p⟩) := by
            rw [sum_add_distrib]
            omega
    _ = ∑ v, k * ∑ x, q ⟨v, x⟩ := by
      apply sum_congr rfl
      intro v _
      exact hlocal v (fun x ↦ q ⟨v, x⟩)
    _ = k * ∑ v, ∑ x, q ⟨v, x⟩ := by rw [mul_sum]

private def endpoint {V E : Type} (g : E → V × V) (z : E × Bool) : V :=
  if z.2 then (g z.1).2 else (g z.1).1

@[simp] private theorem endpoint_false {V E : Type} (g : E → V × V) (e : E) :
    endpoint g (e, false) = (g e).1 := rfl

@[simp] private theorem endpoint_true {V E : Type} (g : E → V × V) (e : E) :
    endpoint g (e, true) = (g e).2 := rfl

private def incidenceSet {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (g : E → V × V) (v : V) : Finset (E × Bool) :=
  univ.filter fun z ↦ endpoint g z = v

private abbrev Incidence {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (g : E → V × V) (v : V) := ↥(incidenceSet g v)

theorem ports_exist {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {k : ℕ} (g : E → V × V)
    (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hdegree : ∀ q : V → ℕ,
      (∑ e, (q (g e).1 + q (g e).2)) = k * ∑ v, q v) :
    ∃ t : E → Fin k × Fin k, ∀ v (q : Fin k → ℕ),
      (∑ e, ((if (g e).1 = v then q (t e).1 else 0) +
        (if (g e).2 = v then q (t e).2 else 0))) = ∑ p, q p := by
  classical
  have hcard (v : V) : Fintype.card (Incidence g v) = k := by
    let q : V → ℕ := fun x ↦ if x = v then 1 else 0
    have h := hdegree q
    have hleft : (∑ e, (q (g e).1 + q (g e).2)) =
        Fintype.card (Incidence g v) := by
      rw [Fintype.card_coe]
      calc
        (∑ e, (q (g e).1 + q (g e).2)) =
            ∑ z : E × Bool, if endpoint g z = v then 1 else 0 := by
              rw [Fintype.sum_prod_type]
              apply sum_congr rfl
              intro e _
              rw [Fintype.sum_bool]
              simp [endpoint, q, add_comm]
        _ = ∑ z ∈ incidenceSet g v, 1 := by
          unfold incidenceSet
          rw [Finset.sum_filter]
        _ = (incidenceSet g v).card := by simp
    rw [hleft] at h
    simpa [q] using h
  let φ (v : V) : Incidence g v ≃ Fin k :=
    Fintype.equivOfCardEq (by simpa using hcard v)
  let port (z : E × Bool) : Fin k :=
    φ (endpoint g z) ⟨z, by simp [incidenceSet]⟩
  let t : E → Fin k × Fin k := fun e ↦ (port (e, false), port (e, true))
  refine ⟨t, ?_⟩
  intro v q
  have hsum : (∑ p, q p) = ∑ z : Incidence g v, q (φ v z) := by
    symm
    exact (Equiv.sum_comp (φ v) q)
  rw [hsum]
  let value (z : E × Bool) : ℕ :=
    if hz : z ∈ incidenceSet g v then q (φ v ⟨z, hz⟩) else 0
  have hsub : (∑ z, value z) = ∑ z : Incidence g v, q (φ v z) := by
    calc
      (∑ z, value z) = ∑ z ∈ incidenceSet g v, value z := by
        symm
        change (∑ z ∈ univ.filter (fun z ↦ endpoint g z = v), value z) = _
        rw [Finset.sum_filter]
        apply sum_congr rfl
        intro z _
        by_cases hz : endpoint g z = v <;> simp [value, incidenceSet, hz]
      _ = ∑ z : Incidence g v, value z :=
        Finset.sum_subtype (incidenceSet g v) (fun _ ↦ Iff.rfl) value
      _ = ∑ z : Incidence g v, q (φ v z) := by
        apply sum_congr rfl
        intro z _
        simp [value]
  rw [← hsub]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  simp only [value, incidenceSet, mem_filter, mem_univ, true_and,
    port, t, endpoint_false, endpoint_true]
  by_cases h1 : (g e).1 = v <;> by_cases h2 : (g e).2 = v
  · exact (hg e (h1.trans h2.symm)).elim
  · subst_vars
    simp only [Bool.false_eq_true, h2]
    norm_num
  · subst_vars
    simp only [Bool.false_eq_true, h1]
    norm_num
  · simp [h1, h2]

#print axioms expansion_loopless
#print axioms expansion_boundary
#print axioms expansion_degree
#print axioms ports_exist

end
end RailBridge.Join
