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
  gapTotal v a D i = 0 ∧
    3 * gapTotal v a D (L.b i) = Fintype.card J ∧
    3 * gapTotal v a D (L.c i) = Fintype.card J

private theorem tune (L : Selection v x a) (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (hw : Law v x a D M) (i : I) (hi : L.r i = i) :
    ∃ D' : J × Bool → V → Bool, ∃ M', Law v x a D' M' ∧ Tuned L D' i ∧
      ∀ k, L.r k = k → k ≠ i → Tuned L D k → Tuned L D' k := by
  have hb := L.left i
  have hc := L.right i
  have hd := h.series_iff.mpr (h.xor_pair (L.diff i) (h.series_iff.mp hb) (h.series_iff.mp hc))
  obtain ⟨E,N,he,hz,h1⟩ := hw.align_at L.root hb (fun j => (hw.valid j).series_equal h hn hb)
  obtain ⟨F,P,hf,hb',hc',h2⟩ := he.balance_at L.root hd (fun j => (he.valid j).series_equal h hn hd)
  refine ⟨_,_,hf,⟨?_,hb',hc'⟩,?_⟩
  · rw [h2 i hb.1 hc.1,hz,mul_zero]
  have ht (l : I) (hl : L.r l ≠ i) : gapTotal v a F l = 2 * gapTotal v a D l := by
    have hli : l ≠ i := fun heq => hl ((congrArg L.r heq).trans hi)
    have hlb : l ≠ L.b i := fun heq => hl ((congrArg L.r heq).trans
      ((L.series_same h hb).symm.trans hi))
    have hlc : l ≠ L.c i := fun heq => hl ((congrArg L.r heq).trans
      ((L.series_same h hc).symm.trans hi))
    rw [h2 l hlb hlc,h1 l hli hlb]
  rintro k hk hki ⟨hk0,hkb,hkc⟩
  unfold Tuned
  rw [ht k (by rwa [hk]),ht (L.b k) (by rwa [← L.series_same h (L.left k),hk]),
    ht (L.c k) (by rwa [← L.series_same h (L.right k),hk]),Fintype.card_prod,Fintype.card_bool]
  omega

private theorem tune_set [Nonempty J] (L : Selection v x a) (h : Point v x)
    (hn : 3 ≤ Fintype.card V) (hw : Law v x a D M)
    (S : Finset I) (hs : ∀ i ∈ S, L.r i = i) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (E : K → V → Bool) (N : K → I → Bool),
      Law v x a E N ∧ ∀ i ∈ S, Tuned L E i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨J,_,inferInstance,D,M,hw,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨K,_,_,E,N,he,ht⟩ := ih (fun k hk => hs k (mem_insert_of_mem hk))
    obtain ⟨F,P,hf,hfi,hp⟩ := tune L h hn he i (hs i (mem_insert_self i S))
    refine ⟨K × Bool,_,inferInstance,F,P,hf,?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl | hk'
    · exact hfi
    exact hp k (hs k hk) (fun e => hi (e ▸ hk')) (ht k hk')

theorem Law.tune_all [Nonempty J] (hw : Law v x a D M) (L : Selection v x a)
    (h : Point v x) (hn : 3 ≤ Fintype.card V) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (E : K → V → Bool) (N : K → I → Bool),
      Law v x a E N ∧ ∀ i, L.r i = i → Tuned L E i := by
  obtain ⟨K,_,_,E,N,he,ht⟩ := tune_set L h hn hw (univ.filter fun i => L.r i = i)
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
