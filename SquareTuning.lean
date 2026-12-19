import SquareAlign
import SquareClasses
import SquareRowParity

/-!
# Simultaneous alignment in all classes

The permutations in one class preserve the frequency of disagreement
at each square in all other classes. Induction gives one list for all classes.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V J : Type} {v : I × Bool × Bool → V} {x : V → V → ℝ}
    {a : I → Bool}

variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype J] {D : J → V → Bool} {M : J → I → Bool}

def Tuned (L : Selection v x a) (D : J → V → Bool) (i : I) : Prop :=
  gapTotal v a D i = 0 ∧ (L.b i ≠ L.c i →
    3 * gapTotal v a D (L.b i) = Fintype.card J ∧
    3 * gapTotal v a D (L.c i) = Fintype.card J)

/-- The cut conditions suffice for the two kinds of class. -/
structure Selection.Coupling (L : Selection v x a) : Prop where
  same : ∀ {D M i k}, State v x a D M → Series v x a i k → M i = M k
  align : ∀ i, L.r i = i → L.b i = L.c i →
    ∀ {J : Type} [Fintype J] {D : J → V → Bool} {M : J → I → Bool},
      Law v x a D M → ∃ D' : J → V → Bool, ∃ M', Law v x a D' M' ∧ gapTotal v a D' i = 0 ∧
        ∀ l, l ≠ i → gapTotal v a D' l = gapTotal v a D l

private theorem tune [Nonempty J] (L : Selection v x a) (h : Frame v x) (ha : L.Coupling)
    (hw : Law v x a D M) (i : I) (hi : L.r i = i) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (E : K → V → Bool) (N : K → I → Bool),
      Law v x a E N ∧ Tuned L E i ∧ ∀ k, L.r k = k → k ≠ i → Tuned L D k → Tuned L E k := by
  by_cases hbc : L.b i = L.c i
  · obtain ⟨E,N,he,hz,h1⟩ := ha.align i hi hbc hw
    refine ⟨J,_,inferInstance,E,N,he,⟨hz,fun hn => (hn hbc).elim⟩,?_⟩
    rintro k hk hki ⟨hk0,hk1⟩
    refine ⟨(h1 k hki).trans hk0,?_⟩
    intro hd
    have hl (l : I) (hs : Series v x a k l) : l ≠ i := by
      intro e
      subst l
      exact hki (hk.symm.trans ((L.series_same h hs).trans hi))
    rw [h1 _ (hl _ (L.left k hd)),h1 _ (hl _ (L.right k hd))]
    exact hk1 hd
  have hb := L.left i hbc
  have hc := L.right i hbc
  have hd := h.series_iff.mpr (h.xor_pair hbc (h.series_iff.mp hb) (h.series_iff.mp hc))
  obtain ⟨E,N,he,hz,h1⟩ := hw.align_at L.root hb (fun j => ha.same (hw.valid j) hb)
  obtain ⟨F,P,hf,hb',hc',h2⟩ := he.balance_at L.root hd (fun j => ha.same (he.valid j) hd)
  refine ⟨J × Bool,_,inferInstance,_,_,hf,⟨?_,fun _ => ⟨hb',hc'⟩⟩,?_⟩
  · rw [h2 i hb.1 hc.1,hz,mul_zero]
  have ht (l : I) (hl : L.r l ≠ i) : gapTotal v a F l = 2 * gapTotal v a D l := by
    have hli : l ≠ i := fun heq => hl ((congrArg L.r heq).trans hi)
    have hlb : l ≠ L.b i := fun heq => hl ((congrArg L.r heq).trans
      ((L.series_same h hb).symm.trans hi))
    have hlc : l ≠ L.c i := fun heq => hl ((congrArg L.r heq).trans
      ((L.series_same h hc).symm.trans hi))
    rw [h2 l hlb hlc,h1 l hli hlb]
  rintro k hk hki ⟨hk0,hk1⟩
  refine ⟨by rw [ht k (by rwa [hk]),hk0,mul_zero],?_⟩
  intro hk'
  obtain ⟨hkb,hkc⟩ := hk1 hk'
  rw [ht (L.b k) (by rwa [← L.series_same h (L.left k hk'),hk]),
    ht (L.c k) (by rwa [← L.series_same h (L.right k hk'),hk]),Fintype.card_prod,Fintype.card_bool]
  omega

private theorem tune_set [Nonempty J] (L : Selection v x a) (h : Frame v x)
    (ha : L.Coupling) (hw : Law v x a D M)
    (S : Finset I) (hs : ∀ i ∈ S, L.r i = i) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (E : K → V → Bool) (N : K → I → Bool),
      Law v x a E N ∧ ∀ i ∈ S, Tuned L E i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨J,_,inferInstance,D,M,hw,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨K,_,_,E,N,he,ht⟩ := ih (fun k hk => hs k (mem_insert_of_mem hk))
    obtain ⟨K',_,_,F,P,hf,hfi,hp⟩ := tune L h ha he i (hs i (mem_insert_self i S))
    refine ⟨K',_,inferInstance,F,P,hf,?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl | hk'
    · exact hfi
    exact hp k (hs k hk) (fun e => hi (e ▸ hk')) (ht k hk')

theorem Law.tune_all [Nonempty J] (hw : Law v x a D M) (L : Selection v x a)
    (h : Frame v x) (ha : L.Coupling) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (E : K → V → Bool) (N : K → I → Bool),
      Law v x a E N ∧ ∀ i, L.r i = i → Tuned L E i := by
  obtain ⟨K,_,_,E,N,he,ht⟩ := tune_set L h ha hw (univ.filter fun i => L.r i = i)
    (fun _ hi => (mem_filter.mp hi).2)
  exact ⟨K,_,inferInstance,E,N,he,fun i hi => ht i (by simp [hi])⟩

omit [DecidableEq V] in
theorem Tuned.aligned {L : Selection v x a} {i : I} (h : Tuned L D i) (j : J) :
    gap v a (D j) i = false := by
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h.1 j (mem_univ _)
  cases he : gap v a (D j) i <;> simp_all [bit]

#print axioms Law.tune_all
#print axioms Tuned.aligned

end
end SquareAxes
