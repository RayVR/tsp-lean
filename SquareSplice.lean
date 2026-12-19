import SquareCouple

/-!
# Permutations on one shore of a two-edge cut

When the two crossing squares keep their status, the two shores
can use different list orders. Each uncut square keeps its distribution.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V J : Type} {v : I × Bool × Bool → V} {x : V → V → ℝ}
    {a : I → Bool}

def gap (v : I × Bool × Bool → V) (a : I → Bool) (D : V → Bool) (i : I) : Bool :=
  D (tip v a i false false) ^^ D (tip v a i true false)

def changeRows (g : V → Bool) (σ : Equiv.Perm J) (D : J → V → Bool)
    (j : J) (u : V) : Bool :=
  D (if g u then σ j else j) u

def changeStatus (v : I × Bool × Bool → V) (g : V → Bool) (σ : Equiv.Perm J) (M : J → I → Bool)
    (j : J) (i : I) : Bool :=
  M (if view v g i (false,false) then σ j else j) i

def Crosses (v : I × Bool × Bool → V) (g : V → Bool) (i : I) : Prop :=
  view v g i (false,false) ≠ view v g i (true,true)

variable {g : V → Bool} {D : J → V → Bool} {M : J → I → Bool}

theorem Rows.diagonal (h : Rows v x a g) (i : I) (s b : Bool) :
    g (tip v a i s b) = view v g i (s,s) :=
  h.2 i (corner (a i) s b) (s,s) (by cases a i <;> simp [axis,corner])

theorem Rows.inside (h : Rows v x a g) {i : I} (hi : Crosses v g i) :
    ∃ s, g (tip v a i s false) = true ∧ g (tip v a i (!s) false) = false := by
  unfold Crosses at hi
  cases h₀ : view v g i (false,false) <;> cases h₁ : view v g i (true,true)
  · exact (hi (h₀.trans h₁.symm)).elim
  · exact ⟨true,by rw [h.diagonal,h₁],by rw [h.diagonal]; exact h₀⟩
  · exact ⟨false,by rw [h.diagonal,h₀],by rw [h.diagonal]; exact h₁⟩
  · exact (hi (h₀.trans h₁.symm)).elim

theorem Series.shore [Fintype I] [DecidableEq I] {i k : I} (h : Series v x a i k) (u : V) :
    ∃ g, Rows v x a g ∧ g u = false ∧ ∀ l, Crosses v g l ↔ l = i ∨ l = k := by
  obtain ⟨_,f,hf,hb⟩ := h
  refine ⟨fun w => f w ^^ f u,⟨?_,?_⟩,Bool.xor_self _,?_⟩
  · intro p q hpq
    exact congrArg (· ^^ f u) (hf.1 p q hpq)
  · intro j p q hpq
    change (view v f j p ^^ f u) = (view v f j q ^^ f u)
    rw [hf.2 j p q hpq]
  intro l
  have he := Finset.ext_iff.mp hb l
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton] at he
  unfold Crosses view
  unfold view at he
  cases f u <;> simpa using he

theorem gap_side (v : I × Bool × Bool → V) (a : I → Bool) (D : V → Bool) (i : I) (s : Bool) :
    gap v a D i = (D (tip v a i s false) ^^ D (tip v a i (!s) false)) := by
  cases s
  · rfl
  exact Bool.xor_comm _ _

theorem Rows.gap_unchanged (hg : Rows v x a g) (σ : Equiv.Perm J) (D : J → V → Bool)
    (j : J) {i : I} (hi : ¬ Crosses v g i) :
    gap v a (changeRows g σ D j) i = gap v a (D (if view v g i (false,false) then σ j else j)) i := by
  have he : view v g i (false,false) = view v g i (true,true) := not_ne_iff.mp hi
  simp only [gap, changeRows,hg.diagonal,he]

variable [Fintype J]

theorem Law.splice_cross {y : V → V → ℝ} (h : Law v x a D M) (hg : Rows v y a g)
    (σ : Equiv.Perm J) (hm : ∀ j i, Crosses v g i → M (σ j) i = M j i)
    (hu : ∀ j u w, 1 ≤ x u w → g u ≠ g w → D (σ j) u = D j u)
    (ht : ∀ u w, u ∉ Set.range v → x u w = 1/2 → g u = g w) :
    Law v x a (changeRows g σ D) (changeStatus v g σ M) := by
  constructor
  · refine fun j => ⟨?_,?_,?_⟩
    · intro u w hw
      by_cases hsame : g u = g w
      · simp only [changeRows,hsame]
        exact (h.valid _).unit u w hw
      have hfix := hu j u w hw hsame
      unfold changeRows
      split_ifs <;> simp only [← (h.valid (σ j)).unit u w hw,← (h.valid j).unit u w hw,hfix]
    · intro i s
      have he : changeStatus v g σ M j i = M (if view v g i (s,s) then σ j else j) i := by
        unfold changeStatus
        by_cases hc : Crosses v g i
        · split_ifs <;> simp [hm j i hc]
        have hj := not_ne_iff.mp (show view v g i (false,false) ≠ view v g i (true,true) → False from hc)
        cases s <;> simp [hj]
      simp only [changeRows,hg.diagonal,he]
      exact (h.valid _).count i s
    intro u w z h0 h1 h2 hne
    simp only [changeRows,← ht u w h0 h1,← ht u z h0 h2]
    exact (h.valid _).triple u w z h0 h1 h2 hne
  intro u
  cases he : g u
  · simpa [changeRows,he] using h.freq u
  simp only [changeRows,he,↓reduceIte]
  rw [Equiv.sum_comp σ (fun j => bit (D j u))]
  exact h.freq u

theorem Law.splice (h : Law v x a D M) (hg : Rows v x a g) (σ : Equiv.Perm J)
    (hm : ∀ j i, Crosses v g i → M (σ j) i = M j i) :
    Law v x a (changeRows g σ D) (changeStatus v g σ M) := by
  apply h.splice_cross hg σ hm
  · exact fun _ u w hw hne => (hne (hg.1 u w (.inl hw))).elim
  intro u w h0 h1
  apply hg.1
  refine .inr ⟨by rw [h1]; norm_num,?_⟩
  rintro i p (hp | hp)
  · exact h0 ⟨_,hp.1.symm⟩
  · exact h0 ⟨_,hp.2.symm⟩

theorem Rows.gap_sum (hg : Rows v x a g) (σ : Equiv.Perm J) (D : J → V → Bool)
    {i : I} (hi : ¬ Crosses v g i) :
    (∑ j, bit (gap v a (changeRows g σ D j) i)) = ∑ j, bit (gap v a (D j) i) := by
  simp_rw [fun j => hg.gap_unchanged σ D j hi]
  cases view v g i (false,false)
  · rfl
  exact Equiv.sum_comp σ (fun j => bit (gap v a (D j) i))

#print axioms Law.splice
#print axioms Rows.gap_sum

end
end SquareAxes
