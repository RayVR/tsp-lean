import EvenComponents
import PartTriple
import CycleMidpoint.Blocks

/-!
# The price of a search with prescribed terminal groups

All edges start at frequency one third. An edge of A has frequency two thirds.
If a sample omits an edge of R, the walk uses two copies.
If a sample misses a mark, one extra repair suffices.
Each step assigns the high frequency only to edges that it removes.
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}

/-- When the search deletes edges, the number of components can increase.
Each new component supplies four units of credit. -/
def searchValue (g : E → V × V) (Q : Finset E) : ℕ :=
  Q.card + 4 * (clusters g Q univ).parts.card

/-- A search on U reduces the edge set from Q to T.
Earlier steps supply P. This step must supply B to later steps.
The last argument is the extra credit for this step. -/
def SearchStep (g : E → V × V) (Q T : Finset E) (U : Finset V) (P B : Finset E)
    (b : ℕ) : Prop :=
  ∃ A R : Finset E, ∃ L : Finset (V × Finset E),
    A ⊆ Q \ T ∧ B ⊆ A ∧ R ⊆ A ∧
    (∀ j ∈ L, j.1 ∈ U ∧ j.2 ⊆ star g j.1 ∧ j.2.card = 2 ∧ j.2 ⊆ P ∪ A) ∧
    (∀ i ∈ L, ∀ j ∈ L, i.1 = j.1 → i = j) ∧
    (∀ X : Finset E, (∀ v ∈ U, Even (X ∩ star g v).card) →
      ∃ D : Finset E, D.card ≤ (L.filter fun j => ¬ (X ∩ j.2).Nonempty).card ∧
      ∀ f : V → Bool, Flat g X f → Flat g R f → Flat g D f →
        Flat g T f → Flat g Q f) ∧
    A.card + 2 * R.card + searchValue g Q ≤ searchValue g T + b

theorem SearchStep.idle (g : E → V × V) (Q P : Finset E) (U : Finset V) :
    SearchStep g Q Q U P ∅ 0 := by
  refine ⟨∅,∅,∅,empty_subset _,Subset.rfl,Subset.rfl,by simp,by simp,?_,?_⟩
  · intro X _
    exact ⟨∅,by simp,fun _ _ _ _ h => h⟩
  simp

theorem SearchStep.weaken (h : SearchStep g Q T U P B b)
    (hu : U ⊆ W) (hp : P ⊆ U₀) (hb : D ⊆ B) (hc : b ≤ c) :
    SearchStep g Q T W U₀ D c := by
  obtain ⟨A,R,L,hA,hB,hR,hm,hd,hf,hw⟩ := h
  refine ⟨A,R,L,hA,hb.trans hB,hR,?_,hd,?_,by omega⟩
  · intro j hj
    obtain ⟨hv,hj',hs,ha⟩ := hm j hj
    exact ⟨hu hv,hj',hs,ha.trans (union_subset_union hp Subset.rfl)⟩
  · intro X he
    exact hf X (fun v hv => he v (hu hv))

theorem SearchStep.compose (h : SearchStep g Q T U P B b)
    (k : SearchStep g T D W (P ∪ B) ∅ c) (hQT : T ⊆ Q) (hDT : D ⊆ T)
    (hd : Disjoint U W) :
    SearchStep g Q D (U ∪ W) P ∅ (b+c) := by
  obtain ⟨A,R,L,hA,hB,hR,hm,hu,hf,hc⟩ := h
  obtain ⟨A',R',L',hA',_,hR',hm',hu',hf',hc'⟩ := k
  refine ⟨A ∪ A',R ∪ R',L ∪ L',?_,empty_subset _,union_subset_union hR hR',?_,?_,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨heQ,heT⟩ := mem_sdiff.mp (hA he)
      exact mem_sdiff.mpr ⟨heQ,fun heD ↦ heT (hDT heD)⟩
    · obtain ⟨heT,heD⟩ := mem_sdiff.mp (hA' he)
      exact mem_sdiff.mpr ⟨hQT heT,heD⟩
  · intro j hj
    rcases mem_union.mp hj with hj|hj
    · obtain ⟨hv,hj',hs,ha⟩ := hm j hj
      exact ⟨mem_union_left _ hv,hj',hs,ha.trans
        (union_subset_union Subset.rfl subset_union_left)⟩
    obtain ⟨hv,hj',hs,ha⟩ := hm' j hj
    refine ⟨mem_union_right _ hv,hj',hs,ha.trans ?_⟩
    rw [union_assoc]
    exact union_subset_union Subset.rfl (union_subset_union hB Subset.rfl)
  · intro i hi j hj he
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact hu i hi j hj he
    · exact (disjoint_left.mp hd (hm i hi).1 (he.symm ▸ (hm' j hj).1)).elim
    · exact (disjoint_left.mp hd (hm j hj).1 (he ▸ (hm' i hi).1)).elim
    exact hu' i hi j hj he
  · intro X he
    obtain ⟨D₁,hD₁,hf₁⟩ := hf X (fun v hv => he v (mem_union_left _ hv))
    obtain ⟨D₂,hD₂,hf₂⟩ := hf' X (fun v hv => he v (mem_union_right _ hv))
    refine ⟨D₁ ∪ D₂,?_,?_⟩
    · have hLL : Disjoint L L' := by
        refine disjoint_left.mpr ?_
        intro i hi hj
        exact (disjoint_left.mp hd (hm i hi).1 (hm' i hj).1).elim
      rw [filter_union,card_union_of_disjoint (hLL.mono (filter_subset _ _)
        (filter_subset _ _))]
      exact (card_union_le D₁ D₂).trans (Nat.add_le_add hD₁ hD₂)
    · intro f hx hr hD ht
      exact hf₁ f hx (fun e he => hr e (mem_union_left _ he))
        (fun e he => hD e (mem_union_left _ he))
        (hf₂ f hx (fun e he => hr e (mem_union_right _ he))
          (fun e he => hD e (mem_union_right _ he)) ht)
  · have := card_union_le A A'
    have := card_union_le R R'
    omega

#print axioms SearchStep.compose

theorem separates_parts {e : E} {f : V → Bool} (hf : Flat g Q f)
    (he : f (g e).1 ≠ f (g e).2) :
    (clusters g Q univ).part (g e).1 ≠ (clusters g Q univ).part (g e).2 := by
  intro heq
  have hmem : (g e).2 ∈ (clusters g Q univ).part (g e).1 :=
    heq.symm ▸ (clusters g Q univ).mem_part (mem_univ _)
  exact he ((mem_part.mp hmem).2.2 f (fun a ha => hf a (mem_inter.mp ha).1))

/-- One link can always be forced if its deletion splits a component. -/
theorem SearchStep.force (P : Finset E) {e : E} (he : e ∈ Q)
    {f : V → Bool} (hf : Flat g (Q.erase e) f)
    (hne : f (g e).1 ≠ f (g e).2) :
    SearchStep g Q (Q.erase e) ∅ P {e} 0 := by
  have hs := join_edge (mem_inside.mpr ⟨mem_univ _, mem_univ _⟩)
    (separates_parts hf hne)
  rw [insert_erase he] at hs
  refine ⟨{e},{e},∅,?_,Subset.rfl,Subset.rfl,by simp,by simp,?_,?_⟩
  · simp [he]
  · intro X _
    refine ⟨∅,by simp,?_⟩
    intro φ _ hr _ ht a ha
    by_cases h : a = e
    · exact hr a (mem_singleton.mpr h)
    exact ht a (mem_erase.mpr ⟨h,ha⟩)
  · have hq := card_erase_add_one he
    simp only [searchValue,card_singleton]
    omega

/-- A forest suffices on the terminal edges. -/
theorem SearchStep.finish (g : E → V × V) (Q P : Finset E) :
    SearchStep g Q ∅ ∅ P ∅ Q.card := by
  induction Q using Finset.induction_on generalizing P with
  | empty => exact idle g ∅ P ∅
  | @insert e Q he ih =>
    have ht : ∃ B : Finset E, SearchStep g (insert e Q) Q ∅ P B 1 := by
      by_cases h : ∀ f : V → Bool, Flat g Q f → f (g e).1 = f (g e).2
      · refine ⟨∅,∅,∅,∅,empty_subset _,Subset.rfl,Subset.rfl,by simp,by simp,?_,?_⟩
        · intro X _
          refine ⟨∅,by simp,?_⟩
          intro f _ _ _ hf a ha
          rcases mem_insert.mp ha with rfl|ha
          · exact h f hf
          exact hf a ha
        · have := clusters_mono (g := g) (U := univ) (subset_insert e Q)
          simp only [searchValue,card_empty,card_insert_of_not_mem he]
          omega
      push_neg at h
      obtain ⟨f,hf,hne⟩ := h
      have hstep := force (g := g) P (mem_insert_self e Q) (f := f)
        (by simpa [he] using hf) hne
      rw [erase_insert he] at hstep
      exact ⟨{e},hstep.weaken Subset.rfl Subset.rfl Subset.rfl (by decide)⟩
    obtain ⟨B,hB⟩ := ht
    simpa [he,Nat.add_comm] using hB.compose (ih (P ∪ B))
      (by simp) (by simp) (by simp)

#print axioms SearchStep.finish

end
end RailBridge.Paired
