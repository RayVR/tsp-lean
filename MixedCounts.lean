import MixedBitLaw
import MixedTriangleCounts
import MixedUnitDegree
import SquareWalkLaw

/-!
# Edge tables for mixed square and triangle points

The mixed table adds the square table and the disjoint triangle table.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V J : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} {a : I → Bool}

/-- Add the square and triangle edges of one walk. -/
def Selection.mixedWalk (L : Selection v x a) (t : T × Fin 3 → V)
    (D : V → Bool) (M : I → Bool) (z : Bool) (u w : V) : ℕ :=
  L.walk D M z u w + triWalk t D u w

theorem Selection.mixedWalk_symm (L : Selection v x a) (h : Mixed v t x)
    {D : V → Bool} {M : I → Bool} (st : State v x a D M)
    (z : Bool) (u w : V) :
    L.mixedWalk t D M z u w = L.mixedWalk t D M z w u := by
  rw [mixedWalk,mixedWalk,L.walk_symm h.toFrame z st,triWalk_symm]

theorem Selection.mixedWalk_zero (L : Selection v x a) (h : Mixed v t x)
    (D : V → Bool) (M : I → Bool) (z : Bool) (u : V) :
    L.mixedWalk t D M z u u = 0 := by
  rw [mixedWalk,L.walk_zero h.toFrame,triWalk_diag t D h.unique]

theorem Selection.mixed_degree_even (L : Selection v x a) (h : Mixed v t x)
    (hn : 3 ≤ Fintype.card V) {D : V → Bool} {M : I → Bool}
    (st : State v x a D M) (z : Bool) (u : V) :
    Even (∑ w, L.mixedWalk t D M z u w) := by
  have hsum : (∑ w, if 1 ≤ x u w then 1 + bit (D u) else 0) =
      (if u ∈ Set.range v ∨ u ∈ Set.range t then 1 else 2) *
        (1 + bit (D u)) := by
    rw [← sum_filter,sum_const,h.unit_degree hn,smul_eq_mul]
  by_cases hv : u ∈ Set.range v
  · rw [if_pos (Or.inl hv),one_mul] at hsum
    obtain ⟨i,s,b,rfl⟩ := tip_range u hv a
    have ht : tip v a i s b ∉ Set.range t := by
      rintro ⟨q,hq⟩
      exact h.apart (i,corner (a i) s b) q hq.symm
    simp only [mixedWalk,sum_add_distrib,h.triWalk_outside D ht,add_zero]
    simp only [L.walk_tip h.toFrame,sum_add_distrib,hsum]
    simpa using L.tip_even st z i s b
  by_cases ht : u ∈ Set.range t
  · rw [if_pos (Or.inr ht),one_mul] at hsum
    obtain ⟨⟨i,p⟩,rfl⟩ := ht
    have hv' : t (i,p) ∉ Set.range v := by
      rintro ⟨q,hq⟩
      exact h.apart q (i,p) hq
    rw [show (∑ w, L.mixedWalk t D M z (t (i,p)) w) =
        (∑ w, L.walk D M z (t (i,p)) w) +
          ∑ w, triWalk t D (t (i,p)) w by simp [mixedWalk,sum_add_distrib]]
    rw [show (∑ w, L.walk D M z (t (i,p)) w) = 1 + bit (D (t (i,p))) by
      simp only [L.walk_outside z D M (t (i,p)) hv',hsum]]
    rw [h.triWalk_row (st.tri h) i p]
    simp [two_mul,even_two_mul]
  rw [if_neg (not_or_intro hv ht)] at hsum
  have hz := h.triWalk_outside D ht
  simp only [mixedWalk,sum_add_distrib,hz,add_zero]
  simp only [L.walk_outside z D M u hv,hsum,even_two_mul]

variable [Fintype J]
variable {D : J → V → Bool} {M : J → I → Bool}

/-- The combined square and triangle tables meet the four-thirds edge bound. -/
theorem Law.mixed_edge_bound (hw : Law v x a D M) (h : Mixed v t x)
    (L : Selection v x a) (ht : ∀ i, L.r i = i → Tuned L D i) (u w : V) :
    3 * (((∑ z : J × Bool, L.mixedWalk t (D z.1) (M z.1) z.2 u w : ℕ) : ℝ)) ≤
      4 * Fintype.card (J × Bool) * x u w := by
  classical
  by_cases he : ∃ i p q, p ≠ q ∧
      ((u = t (i,p) ∧ w = t (i,q)) ∨ (u = t (i,q) ∧ w = t (i,p)))
  · obtain ⟨i,p,q,hpq,huv⟩ := he
    rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hv : t (i,p) ∉ Set.range v := by
        rintro ⟨r,hr⟩
        exact h.apart r (i,p) hr
      simp_rw [Selection.mixedWalk,L.walk_outside _ _ _ _ hv,h.tri i p q hpq]
      norm_num
      have hb := hw.triWalk_edge_bound h (fun j => (hw.valid j).tri h)
        (t (i,p)) (t (i,q))
      rw [Fintype.card_prod,Fintype.card_bool] at hb
      have hb' : ((3 * (∑ z : J × Bool,
          triWalk t (D z.1) (t (i,p)) (t (i,q))) : ℕ) : ℝ) ≤
          ((2 * (Fintype.card J * 2) : ℕ) : ℝ) := by
        exact_mod_cast hb
      push_cast at hb'
      norm_num [Fintype.card_prod,Fintype.card_bool] at hb' ⊢
      nlinarith
    · have hv : t (i,q) ∉ Set.range v := by
        rintro ⟨r,hr⟩
        exact h.apart r (i,q) hr
      simp_rw [Selection.mixedWalk,L.walk_outside _ _ _ _ hv,h.tri i q p (Ne.symm hpq)]
      norm_num
      have hb := hw.triWalk_edge_bound h (fun j => (hw.valid j).tri h)
        (t (i,q)) (t (i,p))
      rw [Fintype.card_prod,Fintype.card_bool] at hb
      have hb' : ((3 * (∑ z : J × Bool,
          triWalk t (D z.1) (t (i,q)) (t (i,p))) : ℕ) : ℝ) ≤
          ((2 * (Fintype.card J * 2) : ℕ) : ℝ) := by
        exact_mod_cast hb
      push_cast at hb'
      norm_num [Fintype.card_prod,Fintype.card_bool] at hb' ⊢
      nlinarith
  · have hz : (∑ z : J × Bool, triWalk t (D z.1) u w) = 0 :=
      h.triWalk_sum_zero u w (by
        intro i p q hpq huv
        exact he ⟨i,p,q,hpq,huv⟩)
    simp only [Selection.mixedWalk,sum_add_distrib,hz,Nat.cast_add,Nat.cast_zero,add_zero]
    exact hw.edge_bound L h.toFrame ht u w

#print axioms Selection.mixedWalk_symm
#print axioms Selection.mixedWalk_zero
#print axioms Selection.mixed_degree_even
#print axioms Law.mixed_edge_bound

end
end SquareAxes
