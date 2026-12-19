import SquareConnected
import SquareEdgeBound
import RailWalkBudget

/-!
# A list of connected even walks from a matching distribution

The oriented cut count is even by the degree sum.
Connectivity makes it positive. The list has size divisible by three.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V J : Type} {v : I × Bool × Bool → V} {x : V → V → ℝ}
    {a : I → Bool}

open RailBridge.Subdivision

theorem cut_count [Fintype V] [DecidableEq V] (e : V → V → ℕ)
    (hs : ∀ u w, e u w = e w u) (hd : ∀ u, e u u = 0) (he : ∀ u, Even (∑ w, e u w))
    (f : V → Bool) (hc : ∃ u w, 0 < e u w ∧ f u ≠ f w) :
    2 ≤ railCut e f ∧ Even (railCut e f) := by
  let S := univ.filter fun u => f u = true
  have ht : univ.filter (fun u => f u = false) = Sᶜ := by ext; simp [S]
  have hn : Even (railCut e f) := by
    unfold railCut
    rw [ht]
    have hh := even_sum (s := S) (fun u => ∑ w, e u w) (fun u _ => he u)
    simp_rw [← sum_add_sum_compl S] at hh
    rw [sum_add_distrib,Nat.even_add] at hh
    exact hh.mp (internal_even e hs hd S)
  refine ⟨?_,hn⟩
  have hp (u w) (hu : f u = true) (hw : f w = false) (hp : 0 < e u w) : 0 < railCut e f := by
    refine hp.trans_le (le_trans (single_le_sum (s := univ.filter fun w => f w = false)
      (f := e u) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨mem_univ _,hw⟩)) ?_)
    exact single_le_sum (f := fun i => ∑ w ∈ univ.filter (fun w => f w = false), e i w)
      (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,hu⟩)
  have hz : 0 < railCut e f := by
    obtain ⟨u,w,hw,hne⟩ := hc
    cases h1 : f u <;> cases h2 : f w
    · exact (hne (h1.trans h2.symm)).elim
    · exact hp w u h2 h1 (by rwa [hs])
    · exact hp u w h1 h2 hw
    exact (hne (h1.trans h2.symm)).elim
  obtain ⟨m,hm⟩ := hn
  omega

variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J]
variable {D : J → V → Bool} {M : J → I → Bool}

theorem Law.walk_budget (hw : Law v x a D M) (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (L : Selection v x a) (active : ∀ i, L.b i ≠ L.c i)
    (ht : ∀ i, L.r i = i → Tuned L D i) :
    ∃ k : ℕ, 0 < k ∧ WalkBudget x k := by
  let k := 2 * ∑ j, bit (D j L.root)
  have hk : Fintype.card (J × Bool) = 3 * k := by
    rw [Fintype.card_prod,Fintype.card_bool,← hw.freq L.root]
    unfold k
    ring
  have hpos := Fintype.card_pos (α := J × Bool)
  let E := (Fintype.equivFinOfCardEq hk).symm
  let W := fun p : J × Bool => L.walk (D p.1) (M p.1) p.2
  refine ⟨k,by omega,fun j => W (E j),?_,?_,?_⟩
  · exact fun j => L.walk_symm h.toFrame (E j).2 (hw.valid _)
  · intro j f hf
    let p := E j
    have st := hw.valid p.1
    have hg (i : I) (hi : L.r i = i) := (ht i hi).aligned p.1
    exact cut_count (W p) (L.walk_symm h.toFrame p.2 st) (L.walk_zero h.toFrame p.2 _ _)
      (L.degree_even p.2 h hn st) f (L.connected h p.2 hn active st hg f hf)
  intro u w
  rw [Equiv.sum_comp E (fun p => W p u w)]
  have hb := hw.edge_bound L h.toFrame ht u w
  rw [hk,Nat.cast_mul,Nat.cast_ofNat] at hb
  change 3 * ((∑ p, W p u w : ℕ) : ℝ) ≤ _ at hb
  linarith

theorem Point.budget_of_law (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (ha : SeriesClasses v x a) (hw : Law v x a D M) : ∃ k : ℕ, 0 < k ∧ WalkBudget x k := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨L,hd⟩ := h.selection ha u
  have hc : L.Coupling := ⟨fun hs hp => hs.series_equal h hn hp,fun i _ he => (hd i he).elim⟩
  obtain ⟨K,_,_,E,N,he,ht⟩ := hw.tune_all L h.toFrame hc
  exact he.walk_budget h hn L hd ht

#print axioms Point.budget_of_law

end
end SquareAxes
