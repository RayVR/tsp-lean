import MatchingDecomposition
import CutCopy
import MarkerRound
import MarkerPrice

/-!
# Rounded cut prices after two vertex copies

An odd cut has a lower bound of two on each doubled perfect matching.
A copy of a vertex changes the parity of each cut that contains it.
The edge between the copies has mean weight one.
For two such edges, opposite pairs of indicator values have equal probability.
The mean of two even costs is an integer.
-/

namespace OddMatching
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {x : V → V → ℝ}

/-- The bound holds if one or two copies make each cut odd and the total size even. -/
theorem round_small (hx : SubtourFeasible x) (c : V → V → ℕ)
    (hs : ∀ a b, c a b = c b a) (hz : ∀ a, c a a = 0)
    (p : V → ℝ) (S : I → Finset V) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ a b, a ≠ b →
      p a + p b + (∑ i, w i * delta (S i) a b) ≤ (c a b : ℝ))
    (D : Finset V) (hd : D.card ≤ 2)
    (hn : Even (Fintype.card V + D.card))
    (ho : ∀ i, Odd ((S i).card + (D ∩ S i).card)) :
    (⌈2 * (∑ v, p v) + 2 * (∑ i, w i)⌉ : ℝ) ≤
      objective (fun a b => (c a b : ℝ)) x := by
  let C := fun a b => (c a b : ℝ)
  have hC (a b : V) : C a b = C b a := by simp only [C, hs a b]
  have h0 (a : V) : C a a = 0 := by simp [C, hz]
  by_cases hem : D = ∅
  · subst D
    simp at ho hn
    apply (of_subtour hx hn).mixture.round c hs
    exact fun _ hy => hy.price C p S w hw ho h
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hem)
  obtain ⟨v, hv, hD⟩ : ∃ v ∈ D, D = {v} ∨ ∃ u, v ≠ u ∧ D = {v,u} := by
    rcases (show D.card = 1 ∨ D.card = 2 by omega) with h1 | h2
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
      exact ⟨v, mem_singleton_self _, Or.inl rfl⟩
    obtain ⟨v, u, hne, rfl⟩ := card_eq_two.mp h2
    exact ⟨v, mem_insert_self _ _, Or.inr ⟨u, hne, rfl⟩⟩
  obtain ⟨z,hz',hedge,hobj,_⟩ := split_vertex hx v
  let c' (a b : Option V) := c (a.getD v) (b.getD v)
  let C' (a b : Option V) := C (a.getD v) (b.getD v)
  let p' (a : Option V) := p (a.getD v)
  let S' (i : I) := copySet v (S i)
  have hprice := copy_price C p S w v (h0 v) h
  have hp' : (∑ a, p' a) = p v + ∑ a, p a := Fintype.sum_option _
  change _ ≤ objective C x
  rw [← hobj C h0 hC]
  change _ ≤ objective C' z
  rcases hD with rfl | ⟨u,hvu,rfl⟩
  · have hn' : Even (Fintype.card (Option V)) := by simpa using hn
    have ho' (i : I) : Odd (S' i).card := by
      rw [show S' i = copySet v (S i) by rfl,copySet_card]
      simpa only [← filter_mem_eq_inter, card_filter, sum_singleton] using ho i
    apply (of_subtour hz' hn').mixture.round_marked c' (fun _ _ => hs _ _)
      none (some v) none (some v) hedge hedge (2 * p v) 0
    intro y hy
    have hh := hy.marker_price C' p' S' w hw ho' none (some v) none (some v)
      (2 * p v) 0 (by simpa only [zero_mul, add_zero] using hprice)
    rw [hp'] at hh
    change _ ≤ objective C' y + _ + _
    linarith
  obtain ⟨z',hz'',hedge',hobj',hkeep⟩ := split_vertex hz' (some u)
  have hkeep' : z' (some none) (some (some v)) = 1 := by
    rw [hkeep _ _ (by simp) (by simp [hvu]),hedge]
  have hn'' : Even (Fintype.card (Option (Option V))) := by
    simpa [hvu, Nat.add_assoc] using hn
  let C'' (a b : Option (Option V)) := C' (a.getD (some u)) (b.getD (some u))
  let p'' (a : Option (Option V)) := p' (a.getD (some u))
  let S'' (i : I) := copySet (some u) (S' i)
  have hp'' : (∑ a, p'' a) = p u + ∑ a, p' a := Fintype.sum_option _
  have ho'' (i : I) : Odd (S'' i).card := by
    simp only [S'', S', copySet_card]
    have hm : some u ∈ copySet v (S i) ↔ u ∈ S i := by simp [copySet]
    simp only [hm, add_assoc]
    simpa only [← filter_mem_eq_inter, card_filter, sum_insert
      (show v ∉ ({u} : Finset V) by simp [hvu]), sum_singleton] using ho i
  have hp2 := copy_price
    (fun a b => C' a b + 2 * p v * edgeInd none (some v) a b) p' S' w
    (some u) (by simp [C', h0, edgeInd]) hprice
  simp_rw [edgeInd_getD (some u) none (some v) (by simp) (by simp [hvu])] at hp2
  rw [← hobj' C' (fun _ => h0 _) (fun _ _ => hC _ _)]
  let c'' (a b : Option (Option V)) := c' (a.getD (some u)) (b.getD (some u))
  apply (of_subtour hz'' hn'').mixture.round_marked c'' (fun _ _ => hs _ _)
    (some none) (some (some v)) none (some (some u)) hkeep' hedge' (2 * p v) (2 * p u)
  intro y hy
  have hh := hy.marker_price C'' p'' S'' w hw ho'' (some none) (some (some v))
    none (some (some u)) (2 * p v) (2 * p u) hp2
  rw [hp'',hp'] at hh
  change _ ≤ objective C'' y + _ + _
  linarith

#print axioms round_small
end
end OddMatching
