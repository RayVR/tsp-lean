import GraphRepresentation
import FirstDegreeFailure

/-!
# A degree block in a half-integral subtour point

The criterion uses only the tight sets of the given point.
A shore without a certificate gives a degree block on a tight partition.
-/
namespace CutParityLaw

open Finset RailBridge FractionalCuts

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {g : E → V × V} {x : V → V → ℝ}

/-- The parts and the full set have tight cuts. No proper union of two or more parts has a tight cut. -/
def TightQuotient (x : V → V → ℝ) {T : Finset V} (P : Finpartition T) : Prop :=
  cutWeight x T = 2 ∧ (∀ A ∈ P.parts, cutWeight x A = 2 ∧ A ⊂ T) ∧
    ∀ Q : Finset (Finset V), Q ⊂ P.parts → 2 ≤ Q.card → cutWeight x (Q.biUnion id) ≠ 2

theorem graph_tight (g : E → V × V) (T : Finset V) :
    cutWeight (graphPoint 4 g) T = 2 ↔ (rim g T).card = 4 := by
  rw [graphPoint_cut,← rim_card]
  norm_num
  constructor
  · intro he
    exact_mod_cast (show ((rim g T).card : ℝ) = 4 by linarith)
  · intro he
    rw [he]
    norm_num

theorem failed_root (hl : ∀ e, (g e).1 ≠ (g e).2) (hx : SubtourFeasible (graphPoint 4 g))
    (o : V) (hn : ¬ OrderedShore g (univ.erase o)) :
    ∃ T : Finset V, o ∉ T ∧ ∃ P : Finpartition T, TightQuotient (graphPoint 4 g) P ∧
      ∃ (r : Fin 4 ≃ ↥(rim g T)) (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i)),
        (∀ i : P.parts, Shore (core g i) (near g i ∘ d i)) ∧
          Obstruction (parentEnd r d) (partLink d) := by
  have hv (v) : (rim g {v}).card = 4 := (graph_tight _ _).mp (hx.degree_two v)
  have hs : (rim g (univ.erase o)).card = 4 := by
    rw [← graph_tight,← compl_singleton,cutWeight_compl hx.symm]
    exact hx.degree_two o
  have hc (T : Finset V) (ht : T ⊆ univ.erase o) (he : T.Nonempty) :
      4 ≤ (rim g T).card := by
    have hne : T ≠ univ := by
      intro heq
      exact not_mem_erase _ _ (ht (heq.symm ▸ mem_univ o))
    have h := hx.subtour T he hne
    rw [graphPoint_cut,← rim_card] at h
    norm_num at h
    exact_mod_cast (show (4 : ℝ) ≤ (rim g T).card by linarith)
  obtain ⟨T,ht,he,P,hP,h⟩ := first_failure hl hv hc hs hn
  refine ⟨T,fun h => not_mem_erase _ _ (ht h),P,?_,h⟩
  simp only [TightQuotient,Ne,graph_tight]
  exact ⟨he,hP⟩

/-- The local theorem is necessary only for sizes in tight quotients of the point. -/
def DegreeRules (x : V → V → ℝ) : Prop :=
  ∀ {T : Finset V} (P : Finpartition T), TightQuotient x P →
    ∀ {B : Type} [Fintype B] (u : Fin 4 → P.parts × Fin 4)
      (e : B → (P.parts × Fin 4) × (P.parts × Fin 4)), ¬ Obstruction u e

theorem orders_at_all_roots (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) (hr : DegreeRules x) :
    ∃ (D : Type) (_ : Fintype D) (d : D → V × V), x = graphPoint 4 d ∧
      (∀ e, (d e).1 ≠ (d e).2) ∧ ∀ o : V, OrderedShore d (univ.erase o) := by
  have hscale (i j) : ∃ m : ℕ, ((4 : ℕ) : ℝ) * x i j = 2 * (m : ℝ) := by
    obtain ⟨m,hm⟩ := hh i j
    exact ⟨m,by push_cast; linarith⟩
  obtain ⟨D,_,d,hl,_,_,rfl⟩ := graph_representation hx 4 (by decide) hscale
  refine ⟨D,_,d,rfl,hl,?_⟩
  intro o
  by_contra hn
  obtain ⟨T,_,P,hP,r,q,_,hf⟩ := failed_root hl hx o hn
  exact hr P hP _ _ hf

#print axioms failed_root
#print axioms orders_at_all_roots

end
end CutParityLaw
