import MixedSeries

/-!
# Selection of the representatives

A class with one or two squares has a terminal cut.
Use its incident square as the representative.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} [Fintype V] [DecidableEq V]

variable [Fintype I] [DecidableEq I]

theorem Frame.mixed_selection (h : Frame v x) (u : V) (hr : Rigid v x)
    (ht : ∀ i, Pinned v x i → ∃ d, Terminal v t x i d) :
    ∃ (a : I → Bool) (L : Selection v x a), L.root = u ∧ ∀ i, L.r i = i → L.b i = L.c i →
      Terminal v t x i (a i) := by
  classical
  obtain ⟨a,ha,hpin⟩ := h.mixed_axes hr ht
  have hs {i j : I} (hp : Partner v x i j) : Series v x a i j := by
    obtain ⟨d,e,he⟩ := hp
    obtain ⟨rfl,rfl⟩ := ha _ _ _ _ he
    exact h.series_iff.mpr he
  let large (i : I) := ∃ j k, j ≠ k ∧ Partner v x i j ∧ Partner v x i k
  have hp (i : I) : ∃ j, (j = i ∨ Partner v x j i) ∧ (large j ∨ Pinned v x j) := by
    rcases hr i with hi | ⟨j,hj,hk⟩
    · exact ⟨i,.inl rfl,.inl hi⟩
    exact ⟨j,hj.imp_right Partner.swap,.inr hk⟩
  have hbc (i : I) : ∃ b c, (b ≠ c → Series v x a i b) ∧
      (b ≠ c → Series v x a i c) ∧ (large i → b ≠ c) := by
    by_cases hi : large i
    · obtain ⟨j,k,hjk,hj,hk⟩ := hi
      exact ⟨j,k,fun _ => hs hj,fun _ => hs hk,fun _ => hjk⟩
    exact ⟨i,i,fun he => (he rfl).elim,fun he => (he rfl).elim,fun he => (hi he).elim⟩
  choose b c hb hc hd using hbc
  obtain ⟨L,hroot,hl,rfl,rfl⟩ := h.select u ha (fun j => large j ∨ Pinned v x j) hp b c hb hc
  refine ⟨a,L,hroot,?_⟩
  intro i hi he
  have hj := hl i
  rw [hi] at hj
  exact hpin i (hj.resolve_left fun hlarge => hd i hlarge he)

#print axioms Frame.mixed_selection

end
end SquareAxes
