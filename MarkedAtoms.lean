import MarkedSplice
import EvenComponents

/-!
# A smallest shore has no proper four-edge cut after contraction

Select a smallest shore with two or more vertices. Its complement can be a singleton.
The proof keeps all edge indices after contraction.
-/

namespace RailBridge.Paired
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V}

/-- Each side of a proper cut has two or more vertices. -/
def SixCuts (g : E → V × V) : Prop :=
  ∀ T : Finset V, 2 ≤ T.card → 2 ≤ Tᶜ.card → 6 ≤ boundary g (fun v => decide (v ∈ T))

omit [DecidableEq E] in
private theorem cut_even (hg : Quartic g) (T : Finset V) :
    Even (boundary g (fun v => decide (v ∈ T))) := by
  have h : EvenState g univ := by
    have hp : Parity g (fun _ => false) := by intro v; simp
    simpa [color] using even_color hp hg false
  rw [← root_size, root_star]
  have hb : (univ.filter fun e => decide ((g e).1 ∈ T) ≠ decide ((g e).2 ∈ T)) =
      Uniform.border g T := by ext e; simp [Uniform.border]
  rw [hb]
  exact Uniform.even_border h T

omit [DecidableEq E] [Fintype V] in
private theorem six_of_smallest {S : Finset V}
    (hq : Quartic (sideGraph g S))
    (hm : ∀ T : Finset V, T ⊆ S → 2 ≤ T.card → T.card < S.card →
      (star (sideGraph g T) none).card ≠ 4) : SixCuts (sideGraph g S) := by
  have aux (H : Finset (Option ↥S)) (hn : none ∉ H) (hu : 2 ≤ H.card)
      (hv : 2 ≤ Hᶜ.card) :
      6 ≤ boundary (sideGraph g S) (fun v => decide (v ∈ H)) := by
    let T := S.filter fun v => sideVertex S v ∈ H
    have hiff (v) : v ∈ T ↔ sideVertex S v ∈ H := by
      by_cases h : v ∈ S
      · simp [T,h]
      · simp [T,h,side_none S h,hn]
    have ht : T.card = H.card := by
      refine card_bij (fun v _ => sideVertex S v) (fun v h => (hiff v).mp h) ?_ ?_
      · intro v hv w hw he
        have h₁ := (mem_filter.mp hv).1
        have h₂ := (mem_filter.mp hw).1
        simpa [sideVertex,h₁,h₂,Subtype.ext_iff] using he
      · rintro (_|v) hv
        · exact (hn hv).elim
        · exact ⟨v.val,(hiff _).mpr (by rwa [side_some]), side_some _ _⟩
    have hlt : T.card < S.card := by
      have hh := card_add_card_compl H
      rw [Fintype.card_option, Fintype.card_coe] at hh
      omega
    have he : (star (sideGraph g T) none).card =
        boundary (sideGraph g S) (fun v => decide (v ∈ H)) := by
      rw [root_size]
      simp only [boundary, sideGraph, hiff]
    obtain ⟨v,hv'⟩ := card_pos.mp (show 0 < H.card by omega)
    have hne := hm T (filter_subset _ _) (by omega) hlt
    rw [he] at hne
    have hl := hq.cuts (fun v => decide (v ∈ H)) ⟨v,none,by simp [hv',hn]⟩
    obtain ⟨k,hk⟩ := cut_even hq H
    omega
  intro H hu hv
  by_cases h : none ∈ H
  · have ht := aux Hᶜ (by simpa) hv (by simpa)
    rwa [← root_size, other_root, root_size] at ht
  · exact aux H h hu hv

theorem SixCuts.simple (hg : Quartic g) (h : SixCuts g) (hn : 4 ≤ Fintype.card V) :
    ∀ u v : V, u ≠ v → (star g u ∩ star g v).card ≤ 1 := by
  intro u v huv
  have hp := h {u,v} (by rw [card_pair huv]) (by rw [card_compl, card_pair huv]; omega)
  simp only [mem_insert,mem_singleton] at hp
  have := pair_boundary hg huv
  omega

omit [DecidableEq E] in
/-- A smallest shore with two or more vertices outside a selected root.
The exterior contraction decreases the number of vertices. -/
theorem root_smallest (hg : Quartic g) (hn : 2 < Fintype.card V) (u : V) :
    ∃ S : Finset V, u ∉ S ∧ Quartic (sideGraph g S) ∧ SixCuts (sideGraph g S) ∧
      3 ≤ Fintype.card (Option ↥S) ∧ Fintype.card (Option ↥S) ≤ Fintype.card V ∧
      Quartic (sideGraph g Sᶜ) ∧ Fintype.card (Option ↥(Sᶜ)) < Fintype.card V := by
  classical
  let F := univ.filter fun T : Finset V =>
    2 ≤ T.card ∧ u ∉ T ∧ (star (sideGraph g T) none).card = 4
  have hf : F.Nonempty := by
    have hcard : ({u}ᶜ : Finset V).card = Fintype.card V - 1 := by simp [card_compl]
    refine ⟨{u}ᶜ, mem_filter.mpr ⟨mem_univ _, by omega, ?_, ?_⟩⟩
    · simp
    · rw [other_root, root_star]
      simpa [star] using hg.degree u
  obtain ⟨S,hS,hm⟩ := exists_min_image F Finset.card hf
  obtain ⟨h2,hu,he⟩ := (mem_filter.mp hS).2
  have ho : S ≠ univ := by rintro rfl; exact hu (mem_univ u)
  have hlt : S.card < Fintype.card V := by
    simpa using card_lt_card (ssubset_univ_iff.mpr ho)
  have hq := side_quartic hg ho he
  refine ⟨S,hu,hq,six_of_smallest hq ?_,?_,?_,side_quartic hg ?_ ?_,?_⟩
  · intro T hsub ht hs' hk
    have hne : u ∉ T := fun h => hu (hsub h)
    exact not_le_of_gt hs' (hm T (mem_filter.mpr ⟨mem_univ _,ht,hne,hk⟩))
  · rw [Fintype.card_option, Fintype.card_coe]; omega
  · rw [Fintype.card_option, Fintype.card_coe]; omega
  · intro h
    have := congrArg Finset.card h
    rw [card_compl, card_univ] at this
    omega
  · rwa [other_root]
  · rw [Fintype.card_option, Fintype.card_coe,card_compl]; omega

/-- A smallest shore with two or more vertices in a simple quartic graph.
The exterior contraction decreases the number of vertices. -/
theorem smallest_side (hg : Quartic g) (hn : 2 < Fintype.card V)
    (hs : ∀ u v : V, u ≠ v → (star g u ∩ star g v).card ≤ 1) :
    ∃ S : Finset V, Quartic (sideGraph g S) ∧ SixCuts (sideGraph g S) ∧
      4 ≤ Fintype.card (Option ↥S) ∧ Fintype.card (Option ↥S) ≤ Fintype.card V ∧
      Quartic (sideGraph g Sᶜ) ∧ Fintype.card (Option ↥(Sᶜ)) < Fintype.card V := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨S,_,hq,hc,h2,hsize,ho,hlt⟩ := root_smallest hg hn u
  have he := hq.degree none
  rw [Fintype.card_option,Fintype.card_coe] at h2
  have h3 : 3 ≤ S.card := by
    by_contra! h
    obtain ⟨u,v,huv,ht⟩ := card_eq_two.mp (show S.card = 2 by omega)
    rw [root_size, ht] at he
    simp only [mem_insert,mem_singleton] at he
    have := pair_boundary hg huv
    have := hs u v huv
    omega
  exact ⟨S,hq,hc,by rw [Fintype.card_option,Fintype.card_coe]; omega,hsize,ho,hlt⟩

#print axioms root_smallest
#print axioms smallest_side
#print axioms SixCuts.simple

end RailBridge.Paired

/-!
# The half-integral bound from one open problem on simple quartic graphs

A graph with no proper cut of size four must supply the four responses at each choice of root.
The proof handles loops, parallel edges and all proper four-edge cuts without a loss.
-/

namespace RailBridge.Paired
open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- The open problem for graphs of maximum order `n`. The distinguished vertex is `none`.
Every other vertex can have an arbitrary prescribed pair of incident edges. -/
def AtomicResponses (n : ℕ) : Prop :=
  ∀ {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
    (G : B → Option W × Option W), Fintype.card (Option W) ≤ n →
    Quartic G → (∀ e, (G e).1 ≠ (G e).2) →
    (∀ a b, a ≠ b → (star G a ∩ star G b).card ≤ 1) → SixCuts G → Responds G

/-- A failure of the marked law implies a failure of the response test on a simple graph.
Each proper cut in this graph has six or more edges. -/
theorem marked_of_responses {n : ℕ} (hr : AtomicResponses n)
    (hn : Fintype.card V ≤ n) (hg : Quartic g) : Marked g := by
  induction n generalizing V E with
  | zero =>
    have := Fintype.card_pos (α := V)
    omega
  | succ n ih =>
    by_contra h
    obtain ⟨W,B,_,_,_,_,_,G,hw,hq,_,hs,hm⟩ := simple_core hg h
    have hw2 := Fintype.one_lt_card (α := W)
    by_cases hw' : Fintype.card W = 2
    · exact hm (marked_two hq hw')
    obtain ⟨S,hi,hc,h4,hsize,ho,hlt⟩ := smallest_side hq (by omega) hs
    apply hm
    apply marked_splice hi
    · apply response_drop
      have ht := trim_graph hi (hc.simple hi h4)
      refine hr _ (by omega) ht.1 (fun e => e.2) ht.2 ?_
      intro T ha hb
      rw [boundary_trim]
      exact hc T ha hb
    · haveI : Nonempty ↥(Sᶜ) := by
        rw [← Fintype.card_pos_iff, Fintype.card_coe,card_compl]
        rw [Fintype.card_option,Fintype.card_coe] at hsize
        omega
      exact ih (fun G hx => hr G (Nat.le_succ_of_le hx)) (by omega) ho

open FractionalCuts in
/-- The four root responses on simple graphs without proper four-edge cuts suffice.
One tour distribution works for all symmetric metrics. -/
theorem half_tours_of_atoms {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hr : AtomicResponses (Fintype.card V)) (o : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, TSPRealTours.IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * TSPRealTours.pathCost c o (l i) o) ≤ (4 / 3 - 1 / (3 * (Fintype.card V : ℝ))) *
        FractionalCuts.objective c x := by
  exact half_tours_of_simple hx hh (fun _ hn hg _ _ => marked_of_responses hr hn hg) o

#print axioms marked_of_responses
#print axioms half_tours_of_atoms

end RailBridge.Paired
