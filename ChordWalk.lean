import ChordParity
import SquareWalkLaw

/-!
# Connectivity and parity after insertion of a chord

The chord and one or two inner sides connect the three cities at the center.
The new walk keeps all external connections.
-/

namespace ChordLift

open Finset FractionalCuts RailBridge.Subdivision

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    {k : ℕ} {f : Fin (3*k) → V → V → ℕ} {m a b : V}

omit [DecidableEq V] in
theorem Cover.constant (hf : Cover x k f) (j : Fin (3*k)) (g : V → Bool)
    (hc : ∀ u v, 0 < f j u v → g u = g v) (u v : V) : g u = g v := by
  by_contra hne
  have hp := (hf.cut j g ⟨u,v,hne⟩).1
  have hz : railCut (f j) g = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro w hw
    by_contra hn
    have he := hc i w (Nat.pos_of_ne_zero hn)
    rw [(mem_filter.mp hi).2,(mem_filter.mp hw).2] at he
    contradiction
  omega

theorem Cover.cross (hf : Cover x k f) (h : Corner m a b)
    (j : Fin (3*k)) {l r t : ℕ} (ht : 0 < t) (hl : 0 < l + r)
    (g : V ⊕ Bool → Bool) (hnc : PathSubtour.Nonconstant g) :
    ∃ u v, 0 < expand m a b (f j) l r t u v ∧ g u ≠ g v := by
  by_contra! he
  have hc : g (.inr false) = g (.inr true) :=
    he (.inr false) (.inr true) (by simpa [expand] using ht)
  have hi (d : Bool) : g (.inr d) = g (.inl m) := by
    have hh : g (.inr false) = g (.inl m) := by
      by_cases hp : 0 < l
      · exact he _ _ (by simpa [expand] using hp)
      have hr : 0 < r := by omega
      exact hc.trans (he _ _ (by simpa [expand] using hr))
    cases d
    · exact hh
    exact hc.symm.trans hh
  have ho (u v : V) (hp : 0 < f j u v) : g (.inl u) = g (.inl v) := by
    by_cases hm : (u = m ∧ (v = a ∨ v = b)) ∨ (v = m ∧ (u = a ∨ u = b))
    · rcases hm with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩
      · exact (hi false).symm.trans (he _ _ (by simpa [expand,h.ma.symm] using hp))
      · exact (hi true).symm.trans (he _ _ (by simpa [expand,h.mb.symm] using hp))
      · exact (he _ _ (by simpa [expand,h.ma.symm] using hp)).trans (hi false)
      · exact (he _ _ (by simpa [expand,h.mb.symm] using hp)).trans (hi true)
    exact he _ _ (by simpa only [expand,if_neg hm] using hp)
  have hun (u : V ⊕ Bool) : g u = g (.inl m) := by
    cases u with
    | inl i => exact hf.constant j (fun q => g (.inl q)) ho i m
    | inr d => exact hi d
  obtain ⟨u,v,huv⟩ := hnc
  exact huv ((hun u).trans (hun v).symm)

theorem Cover.expanded_cut (hf : Cover x k f) (hx : SubtourFeasible x) (h : Corner m a b)
    (j : Fin (3*k)) {l r t : ℕ} (ht : 0 < t) (hl : 0 < l + r)
    (ha : Even (f j m a + l + t)) (hb : Even (f j m b + r + t))
    (g : V ⊕ Bool → Bool) (hg : PathSubtour.Nonconstant g) :
    2 ≤ railCut (expand m a b (f j) l r t) g ∧
      Even (railCut (expand m a b (f j) l r t) g) := by
  refine SquareAxes.cut_count _ (expand_symm (hf.symm j)) (expand_zero (hf.diag hx j))
    ?_ g (hf.cross h j ht hl g hg)
  rintro (v | d)
  · by_cases hv : v = m
    · subst v
      have he := hf.degree_even hx h.ma j m
      have hr := h.row_center (f j) l r t
      rw [Nat.even_iff] at ha hb he ⊢
      omega
    rw [h.row_other _ _ _ _ hv]
    exact hf.degree_even hx h.ma j v
  rw [h.row_tip]
  cases d
  · exact ha
  exact hb

#print axioms Cover.expanded_cut

end
end ChordLift
