import SquareSplice

/-!
# Changes in the relative positions of doubled ends

One permutation makes the two doubled ends of a square agree.
A second permutation changes the agreement bit at two unmatched squares.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V J : Type} {v : I × Bool × Bool → V} {x : V → V → ℝ}
    {a : I → Bool}

variable [Fintype J]
    {D : J → V → Bool} {M : J → I → Bool} {i k : I}

def gapTotal (v : I × Bool × Bool → V) (a : I → Bool) (D : J → V → Bool) (i : I) : ℕ :=
  ∑ j, bit (gap v a (D j) i)

omit [Fintype J] in
private theorem keep (σ : Equiv.Perm J) (M : J → I → Bool)
    (he : ∀ j, M j i = M j k) (hm : ∀ j, M (σ j) i = M j i)
    {g : V → Bool} (hb : ∀ l, Crosses v g l ↔ l = i ∨ l = k) :
    ∀ j l, Crosses v g l → M (σ j) l = M j l := by
  intro j l hl
  rcases (hb l).mp hl with rfl | rfl
  · exact hm j
  rw [← he,hm,he]

theorem Law.align_at [Fintype I] [DecidableEq I] (h : Law v x a D M) (u : V) (hs : Series v x a i k)
    (he : ∀ j, M j i = M j k) :
    ∃ D' : J → V → Bool, ∃ M', Law v x a D' M' ∧ gapTotal v a D' i = 0 ∧
      ∀ l, l ≠ i → l ≠ k → gapTotal v a D' l = gapTotal v a D l := by
  obtain ⟨g,hg,_,hb⟩ := hs.shore u
  obtain ⟨s,h1,h0⟩ := hg.inside ((hb i).mpr (.inl rfl))
  obtain ⟨σ,hσ⟩ := align (h.match_freq i) (h.freq (tip v a i s false))
    (h.freq (tip v a i (!s) false)) (fun j hj => (h.valid j).off hj _ _)
    (fun j hj => (h.valid j).off hj _ _)
  refine ⟨_,_,h.splice hg σ (keep σ M he (fun j => (hσ j).1) hb),?_,?_⟩
  · refine sum_eq_zero fun j _ => ?_
    rw [gap_side _ _ _ i s]
    simp only [changeRows,h1,h0,↓reduceIte,Bool.false_eq_true,(hσ j).2,Bool.xor_self]
    rfl
  intro l hli hlk
  exact hg.gap_sum σ D (by simp [hb,hli,hlk])

private theorem gap_reverse {g : V → Bool} (h : Law v x a D M) (σ : Equiv.Perm J)
    (hm : ∀ j, M (σ j) i = M j i) {s : Bool}
    (h1 : g (tip v a i s false) = true) (h0 : g (tip v a i (!s) false) = false)
    (hf : ∀ j, M j i = false →
      D (σ j) (tip v a i s false) = !D j (tip v a i s false)) :
    3 * (gapTotal v a (changeRows g σ D) i + gapTotal v a D i) = 2 * Fintype.card J := by
  have ht (j) : bit (gap v a (changeRows g σ D j) i) + bit (gap v a (D j) i) + bit (M j i) = 1 := by
    rw [gap_side _ _ _ i s, gap_side v a (D j) i s]
    simp only [changeRows,h1,h0,↓reduceIte,Bool.false_eq_true]
    cases he : M j i
    · rw [hf j he]
      cases D j (tip v a i s false) <;> cases D j (tip v a i (!s) false) <;> rfl
    · rw [(h.valid j).off he,(h.valid j).off he,(h.valid (σ j)).off ((hm j).trans he)]
      rfl
  have hh := sum_congr (s₁ := univ) rfl fun j _ => ht j
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at hh
  have hfq := h.match_freq i
  unfold gapTotal
  omega

private def mix {A : Type} (d e : J → A) (j : J × Bool) : A := if j.2 then d j.1 else e j.1

private theorem mix_law {D' : J → V → Bool} {M' : J → I → Bool}
    (h : Law v x a D M) (h' : Law v x a D' M') :
    Law v x a (mix D D') (mix M M') := by
  constructor
  · rintro ⟨j,t⟩
    cases t
    · exact h'.valid j
    · exact h.valid j
  intro u
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,mix,↓reduceIte,Bool.false_eq_true,sum_add_distrib,
    Fintype.card_prod,Fintype.card_bool]
  have h1 := h.freq u
  have h2 := h'.freq u
  omega

private theorem gap_mix (D D' : J → V → Bool) (i : I) :
    gapTotal v a (mix D D') i = gapTotal v a D i + gapTotal v a D' i := by
  simp [gapTotal,Fintype.sum_prod_type,Fintype.sum_bool,mix,sum_add_distrib,add_comm]

theorem Law.balance_at [Fintype I] [DecidableEq I] (h : Law v x a D M) (u : V)
    (hs : Series v x a i k) (he : ∀ j, M j i = M j k) :
    ∃ D' : J × Bool → V → Bool, ∃ M', Law v x a D' M' ∧
      3 * gapTotal v a D' i = Fintype.card (J × Bool) ∧
      3 * gapTotal v a D' k = Fintype.card (J × Bool) ∧
      ∀ l, l ≠ i → l ≠ k → gapTotal v a D' l = 2 * gapTotal v a D l := by
  obtain ⟨g,hg,_,hb⟩ := hs.shore u
  obtain ⟨s,hi1,hi0⟩ := hg.inside ((hb i).mpr (.inl rfl))
  obtain ⟨t,hk1,hk0⟩ := hg.inside ((hb k).mpr (.inr rfl))
  obtain ⟨σ,hσ⟩ := reverse_pair (h.match_freq i) (h.freq (tip v a i s false))
    (h.freq (tip v a k t false)) (fun j hj => (h.valid j).off hj _ _)
    (fun j hj => (h.valid j).off ((he j).symm.trans hj) _ _)
  have hm := keep σ M he (fun j => (hσ j).1) hb
  refine ⟨_,_,mix_law (h.splice hg σ hm) h,?_,?_,?_⟩
  · rw [gap_mix,Fintype.card_prod,Fintype.card_bool,mul_comm _ 2]
    exact gap_reverse h σ (fun j => (hσ j).1) hi1 hi0 (fun j hj => ((hσ j).2 hj).1)
  · rw [gap_mix,Fintype.card_prod,Fintype.card_bool,mul_comm _ 2]
    exact gap_reverse h σ (fun j => hm j k ((hb k).mpr (.inr rfl))) hk1 hk0
      (fun j hj => ((hσ j).2 ((he j).trans hj)).2)
  intro l hli hlk
  rw [gap_mix,two_mul]
  exact congrArg (· + gapTotal v a D l) (hg.gap_sum σ D (by simp [hb,hli,hlk]))

#print axioms Law.align_at
#print axioms Law.balance_at

end
end SquareAxes
