import BoundaryPrices.RootWidth

/-!
# Total repair frequencies on a clean six-edge cut

A quartic atom has at least three internal edges across each proper cut of
the shore with distinct port vertices. The opposite shore supplies at least
one edge after deletion of the root. Only one split can need that edge.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {X Y : Type} {f : X → Row E} {h : Y → Row E}

variable [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}

/-- Use three for every choice of the minority pair. A larger lower bound
on the size of each cut with a split increases the allowance for that split.
This applies to arbitrary masses of the two laws. -/
theorem atom_route (hg : Quartic g) (hc : SixCuts g)
    (hinj : Set.InjOn (port g S) (border g S))
    (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j)
    {r s : ℝ} (hl' : 0 ≤ r) (hr' : 0 ≤ s)
    {m : ℕ} (hwidth : m = 3 ∨
      ∀ W ⊆ S, (A ∩ border g W).card = 2 → m ≤ (across g S W).card)
    (hs : ∀ k, (∑ i ∈ univ.filter (fun i => splitAt g u S b A o f i k), p i) +
      (∑ j ∈ univ.filter (fun j => splitAt g u Sᶜ b A o h j k), q j) ≤
        (∑ j, q j) + (m*r + s))
    (hm : (∑ i ∈ univ.filter (fun i => splitTest (splitAt g u S b A o f) none i), p i) +
      (∑ j ∈ univ.filter (fun j => banTest (splitAt g u Sᶜ b A o h) none j), q j) ≤
        (∑ j, q j) + 6*r) :
    Routed p q (fun i j => Valid g u (glue g S (f i) (h j)))
      (fun i j e => e ∈ inside g S ∪ inside g (Sᶜ.erase u) ∧
        Valid g u ((glue g S (f i) (h j)).addEdges {e}))
      (fun e => if e ∈ inside g S then r else s) := by
  let cap (e : E) : ℝ := if e ∈ inside g S then r else s
  have hcap (e) : 0 ≤ cap e := by unfold cap; split <;> assumption
  have h3 := atom_inside hg hc hd.1 hinj hu
  have hin (W : Finset V) {a : ℕ} (hn : a ≤ (across g S W).card) :
      (a : ℝ) * r ≤ ∑ e ∈ across g S W, cap e := by
    calc
      _ ≤ ((across g S W).card : ℝ) * r :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hl'
      _ = ∑ _e ∈ across g S W, r := by rw [sum_const,nsmul_eq_mul]
      _ = _ := sum_congr rfl fun e he => (if_pos (mem_inter.mp he).1).symm
  have hmin (W : Finset V) (hw : W ⊆ S) (hn : W.Nonempty) (hy : (S \ W).Nonempty) :
      3 * r ≤ ∑ e ∈ across g S W, cap e := by
    simpa using hin W (h3 W hw hn hy)
  have hA : A ⊆ border g S := ha ▸ inter_subset_right
  have hA' : A ⊆ border g (Sᶜ.erase u) := fun _ he => outside_ports hd (hA he)
  have hout (W : Finset V) (hw : W ⊆ Sᶜ.erase u) (he : (A ∩ border g W).card = 2) :
      s ≤ ∑ e ∈ across g (Sᶜ.erase u) W, cap e := by
    obtain ⟨hn,hy⟩ := split_nontrivial hA' h4 hw he
    obtain ⟨e,he'⟩ := card_pos.mp (outside_connected hg hc hu hd.1 W hw hn hy)
    have he'' : e ∉ inside g S := fun h =>
      mem_compl.mp (mem_erase.mp (mem_across.mp he').1).2 (mem_inside.mp h).1
    calc
      _ = cap e := (if_neg he'').symm
      _ ≤ _ := single_le_sum (f := cap) (fun e _ => hcap e) he'
  have hmass : (∑ i ∈ univ.filter (fun i => splitTest (splitAt g u S b A o f) none i), p i) +
      (∑ j ∈ univ.filter (fun j => banTest (splitAt g u Sᶜ b A o h) none j), q j) ≤
        (∑ j, q j) + 2*(3 * r) := by
    exact hm.trans_eq (by ring)
  have h := two_shores hu hd ha h4 ho hl hr hp hq he hcap hmin
  obtain ⟨_,route⟩ := h (by
    intro k W hw hk Z hz hk'
    have he : (A ∩ border g W).card = 2 := by
      rw [hk]; exact (mem_powersetCard.mp k.property).2
    have he' : (A ∩ border g Z).card = 2 := by rw [hk',← hk]; exact he
    have ht : m ≤ (across g S W).card := by
      rcases hwidth with rfl|hm'
      · obtain ⟨hn,hy⟩ := split_nontrivial hA h4 hw he
        exact h3 W hw hn hy
      exact hm' W hw he
    exact (hs k).trans (add_le_add_left (add_le_add (hin W ht) (hout Z hz he')) _)) hmass
  exact route.change fun _ _ _ h => Or.inr ⟨h.1,h.2.1⟩

#print axioms atom_route

/-- This bound includes the initial repairs on both shores. -/
theorem atom_budget (hg : Quartic g) (hc : SixCuts g)
    (hinj : Set.InjOn (port g S) (border g S))
    (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hp' : ∑ i, p i = 1) (hq' : ∑ j, q j = 1)
    {θ η : ℝ} (htheta : θ ≤ 1/6) (heta : η ≤ 1/6)
    (hle : ∀ e ∈ inside g S, (∑ i, if e ∈ (f i).H then p i else 0) ≤ θ)
    (hre : ∀ e ∉ inside g S, (∑ j, if e ∈ (h j).H then q j else 0) ≤ η)
    {m : ℕ} (hwidth : m = 3 ∨
      ∀ W ⊆ S, (A ∩ border g W).card = 2 → m ≤ (across g S W).card)
    (hs : ∀ k, (∑ i ∈ univ.filter (fun i => splitAt g u S b A o f i k), p i) +
      (∑ j ∈ univ.filter (fun j => splitAt g u Sᶜ b A o h j k), q j) ≤
        1 + (m * (1/6 - θ) + (1/6 - η)))
    (hm : (∑ i ∈ univ.filter (fun i => splitTest (splitAt g u S b A o f) none i), p i) +
      (∑ j ∈ univ.filter (fun j => banTest (splitAt g u Sᶜ b A o h) none j), q j) ≤
        2 - 6*θ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (z : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (H : Ω → Finset E),
      (∀ w, 0 ≤ z w) ∧ (∑ w, z w = 1) ∧
      (∀ a c, (∑ w, z w * (a (x w) + c (y w))) = mean p q a c) ∧
      (∀ w, (H w).card ≤ 1 ∧ H w ⊆ inside g S ∪ inside g (Sᶜ.erase u) ∧
        Valid g u ((glue g S (f (x w)) (h (y w))).addEdges (H w))) ∧
      ∀ e, (∑ w, if e ∈ (glue g S (f (x w)) (h (y w))).H ∪ H w then z w else 0) ≤ 1/6 := by
  have hroute := atom_route hg hc hinj hu hd ha h4 ho hl hr hp hq (hp'.trans hq'.symm)
    (sub_nonneg.mpr htheta) (sub_nonneg.mpr heta) hwidth
    (by intro k; rw [hq']; exact hs k) (by rw [hq']; exact hm.trans_eq (by ring))
  nth_rw 1 [← hp']
  refine total_law (B := fun _ => 1/6) hroute ?_
  intro e
  by_cases hmem : e ∈ inside g S
  · simp only [if_pos hmem]
    linarith only [hle e hmem]
  simp only [if_neg hmem]
  linarith only [hre e hmem]

#print axioms atom_budget

end
end RailBridge.ShorePrice
