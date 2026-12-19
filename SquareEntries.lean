import SquareCounts
import SquareUnitDegree

/-!
# The edge table of one walk

Each unit edge has one or two copies.
The two neighbors of a corner on a square receive the row and cross counts.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V J : Type} {v : I × Bool × Bool → V} {x : V → V → ℝ}
    {a : I → Bool}

variable [Fintype V] [DecidableEq V]

theorem Frame.tip_eq (h : Frame v x) {i j : I} {s b t c : Bool} :
    tip v a i s b = tip v a j t c ↔ i = j ∧ s = t ∧ b = c := by
  rw [tip,tip,h.injective.eq_iff,Prod.mk.injEq]
  by_cases he : i = j
  · subst j
    cases a i <;> simp [corner,and_comm]
  simp [he]

omit [Fintype V] [DecidableEq V] in
theorem tip_range (u : V) (hu : u ∈ Set.range v) (a : I → Bool) :
    ∃ i s b, u = tip v a i s b := by
  obtain ⟨⟨i,p,q⟩,rfl⟩ := hu
  cases he : a i
  · exact ⟨i,p,q,by simp [tip,corner,he]⟩
  exact ⟨i,q,p,by simp [tip,corner,he]⟩

theorem Frame.tip_halves (h : Frame v x) (a : I → Bool) (i : I) (s b : Bool) :
    x (tip v a i s b) (tip v a i s (!b)) = 1 / 2 ∧
    x (tip v a i s b) (tip v a i (!s) b) = 1 / 2 := by
  have hr (p q : Bool × Bool) (he : next p = q ∨ next q = p) : x (v (i,p)) (v (i,q)) = 1/2 := by
    rcases he with rfl | rfl
    · exact h.half i p
    rw [h.feasible.symm]
    exact h.half i q
  unfold tip
  constructor <;> apply hr <;> cases a i <;> cases s <;> cases b <;> decide

variable [Fintype I] [DecidableEq I]

def Selection.walk (L : Selection v x a) (D : V → Bool) (M : I → Bool)
    (z : Bool) (u w : V) : ℕ :=
  (if 1 ≤ x u w then 1 + bit (D u) else 0) +
    ∑ i, ∑ s : Bool,
      ((if s(u,w) = s(tip v a i s false,tip v a i s true) then L.rowUse D M z i s else 0) +
      (if s(u,w) = s(tip v a i false s,tip v a i true s) then L.crossUse D M i s else 0))

variable (L : Selection v x a) (h : Frame v x)
    {D : V → Bool} {M : I → Bool} (z : Bool)

include h

theorem Selection.walk_symm (st : State v x a D M) (u w : V) :
    L.walk D M z u w = L.walk D M z w u := by
  unfold walk
  rw [h.feasible.symm w u,Sym2.eq_swap (a := w) (b := u)]
  split
  · rename_i hw
    rw [st.unit u w hw]
  rfl

theorem Selection.walk_tip (D : V → Bool) (M : I → Bool) (i : I) (s b : Bool) (w : V) :
    L.walk D M z (tip v a i s b) w =
      (if 1 ≤ x (tip v a i s b) w then 1 + bit (D (tip v a i s b)) else 0) +
      (if w = tip v a i s (!b) then L.rowUse D M z i s else 0) +
      (if w = tip v a i (!s) b then L.crossUse D M i b else 0) := by
  unfold walk
  rw [sum_eq_single i,add_assoc]
  · cases s <;> cases b <;> simp [Fintype.sum_bool,Sym2.eq_iff,h.tip_eq]
    omega
  · intro j _ hj
    simp [Sym2.eq_iff,h.tip_eq,Ne.symm hj]
  · simp

omit h in
theorem Selection.walk_outside (D : V → Bool) (M : I → Bool) (u : V)
    (hu : u ∉ Set.range v) (w : V) :
    L.walk D M z u w = if 1 ≤ x u w then 1 + bit (D u) else 0 := by
  have he (i s b) : u ≠ tip v a i s b := fun hp => hu ⟨_,hp.symm⟩
  simp [walk,Sym2.eq_iff,he]

theorem Selection.walk_unit (D : V → Bool) (M : I → Bool) (u w : V) (hu : 1 ≤ x u w) :
    L.walk D M z u w = 1 + bit (D u) := by
  by_cases hv : u ∈ Set.range v
  · obtain ⟨i,s,b,rfl⟩ := tip_range u hv a
    have he := h.tip_halves a i s b
    have h1 : w ≠ tip v a i s (!b) := by intro hw; rw [hw,he.1] at hu; norm_num at hu
    have h2 : w ≠ tip v a i (!s) b := by intro hw; rw [hw,he.2] at hu; norm_num at hu
    simp [L.walk_tip h,hu,h1,h2]
  rw [L.walk_outside z D M u hv, if_pos hu]

theorem Selection.walk_row (D : V → Bool) (M : I → Bool) (i : I) (s b : Bool) :
    L.walk D M z (tip v a i s b) (tip v a i s (!b)) = L.rowUse D M z i s := by
  rw [L.walk_tip h,(h.tip_halves a i s b).1]
  norm_num [h.tip_eq]

theorem Selection.walk_cross (D : V → Bool) (M : I → Bool) (i : I) (s b : Bool) :
    L.walk D M z (tip v a i s b) (tip v a i (!s) b) = L.crossUse D M i b := by
  rw [L.walk_tip h,(h.tip_halves a i s b).2]
  norm_num [h.tip_eq]

theorem Selection.walk_zero (D : V → Bool) (M : I → Bool) (u : V) :
    L.walk D M z u u = 0 := by
  by_cases hv : u ∈ Set.range v
  · obtain ⟨i,s,b,rfl⟩ := tip_range u hv a
    simp [L.walk_tip h,h.feasible.diag_zero,h.tip_eq]
  simp [L.walk_outside z D M u hv,h.feasible.diag_zero]

omit h in
theorem Selection.degree_even (h : Point v x) (hn : 3 ≤ Fintype.card V) (st : State v x a D M) (u : V) :
    Even (∑ w, L.walk D M z u w) := by
  have hsum : (∑ w, if 1 ≤ x u w then 1 + bit (D u) else 0) =
      (if u ∈ Set.range v then 1 else 2) * (1 + bit (D u)) := by
    rw [← sum_filter,sum_const,h.unit_degree hn,smul_eq_mul]
  by_cases hv : u ∈ Set.range v
  · rw [if_pos hv,one_mul] at hsum
    obtain ⟨i,s,b,rfl⟩ := tip_range u hv a
    simp only [L.walk_tip h.toFrame,sum_add_distrib,hsum]
    simpa using L.tip_even st z i s b
  rw [if_neg hv] at hsum
  simp only [L.walk_outside z D M u hv,hsum,even_two_mul]

#print axioms Selection.walk_symm
#print axioms Selection.degree_even

end
end SquareAxes
