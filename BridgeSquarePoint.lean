import ForceSwitch
import SquareSwitchTour
import SquareCutPrice
import SquareCutCenter

/-!
# Full switches at bridges and half switches elsewhere

Fix the bridges of a connected quotient subgraph at one.
Each other edge in that subgraph can occur in a switch tour or be absent from one.
This suffices for all subtour cuts at the center of the face.
-/

namespace FundamentalMatch

open Finset FractionalCuts RailBridge

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hv hw

omit [DecidableEq F] in
theorem bridge_square_point
    (hn : 3 ≤ Fintype.card W) (r : W)
    (A : Finset I) (hcA : Connected (squareEnds v pi) A)
    (a : I → ℝ) (ho : ∀ i ∉ A, a i = 0)
    (hi : ∀ i ∈ A,
      (Connected (squareEnds v pi) (A.erase i) ∧ a i = 1/2) ∨
      (¬Connected (squareEnds v pi) (A.erase i) ∧ a i = 1)) :
    SubtourFeasible (squareTable v M H L a) := by
  have hval (i) : a i = 0 ∨ a i = 1/2 ∨ a i = 1 := by
    by_cases h : i ∈ A
    · exact Or.inr ((hi i h).imp And.right And.right)
    exact Or.inl (ho i h)
  apply square_of_cuts hM hH hL
    (fun i => by rcases hval i with h | h | h <;> norm_num [h])
    (fun i => by rcases hval i with h | h | h <;> norm_num [h])
  · intro p
    obtain ⟨⟨i,b,d⟩,rfl⟩ := v.surjective p
    simp [hv]
  · intro p
    obtain ⟨⟨i,b,d⟩,rfl⟩ := v.surjective p
    simp [hw]
  intro U hU hproper
  obtain ⟨B,w,hgain,hcut⟩ := square_cut_price v M H L hM hH hL hv hw U
  rw [hcut]
  have pick (T : Finset I) (ht : T ⊆ A) (hT : Connected (squareEnds v pi) T) :
      ∃ S : Finset I, S ⊆ T ∧ Connected (squareEnds v pi) S ∧
      (∀ i, a i ≠ 1/2 → (if i ∈ S then (1 : ℝ) else 0) = a i) ∧
      2 ≤ B + ∑ i, (if i ∈ S then (1 : ℝ) else 0) * w i := by
    obtain ⟨S,hst,hS⟩ := square_switch_tour hs hM hH hL hc hv hw T hT hn r
    have hsc := switch_connected hs hMi hHi hv hw S hS.1
    refine ⟨S,hst,hsc,?_,?_⟩
    · intro i h
      by_cases hm : i ∈ A
      · obtain ⟨hbridge,h1⟩ := (hi i hm).resolve_left (fun h' => h h'.2)
        have hmem : i ∈ S := by
          by_contra hmiss
          exact hbridge (connected_mono hsc (fun j hj =>
            mem_erase.mpr ⟨fun e => hmiss (e ▸ hj),ht (hst hj)⟩))
        rw [if_pos hmem,h1]
      rw [if_neg (fun e => hm (ht (hst e))),ho i hm]
    · have hmin := hS.1.subtour U hU hproper
      rw [hcut] at hmin
      exact hmin
  have hbin (S : Finset I) (i : I) :
      (if i ∈ S then (1 : ℝ) else 0) = 0 ∨ (if i ∈ S then (1 : ℝ) else 0) = 1 := by
    split <;> simp
  refine cut_center B w a hgain hval ?_ ?_ ?_
  · intro b hb
    rw [← hcut]
    refine sum_nonneg fun p _ => sum_nonneg fun q _ => table_nonneg ?_ ?_ p q
    · rcases hb (v.symm p).1 with h | h <;> norm_num [h]
    · rcases hb (v.symm p).1 with h | h <;> norm_num [h]
  · obtain ⟨S,_,_,hf,hl⟩ := pick A (Subset.refl _) hcA
    exact ⟨_,hbin S,hf,hl⟩
  intro j hj d hd
  have hjA : j ∈ A := by
    by_contra h
    linarith [ho j h]
  rcases hd with rfl | rfl
  · have ht := ((hi j hjA).resolve_right (fun h => by linarith [h.2])).1
    obtain ⟨S,hS,_,hf,hl⟩ := pick _ (erase_subset j A) ht
    exact ⟨_,hbin S,hf,if_neg (fun h => (mem_erase.mp (hS h)).1 rfl),hl⟩
  have hdif : (squareEnds v pi j).1 ≠ (squareEnds v pi j).2 := by
    have h := he (v (j,false,false))
    rw [hw] at h
    exact Ne.symm h
  obtain ⟨T,ht,hT,hforce⟩ := force_edge _ A hcA j hjA hdif
  obtain ⟨S,hst,hsc,hf,hl⟩ := pick T ht hT
  exact ⟨_,hbin S,hf,if_pos (hforce S hst hsc),hl⟩

#print axioms bridge_square_point

end FundamentalMatch
