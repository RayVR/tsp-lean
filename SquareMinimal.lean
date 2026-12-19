import SquareLaminar
import SquareRowParity
import SquareClasses

/-!
# The minimum unmatched shore

If an optional row changes at an unmatched square, parity forces
the same condition at a smaller shore.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {x : V → V → ℝ} {a : I → Bool}

def shoreSet (L : Selection v x a) (i : I) : Finset V :=
  univ.filter fun u => L.shore i u = true

private def rowTerm (L : Selection v x a) (f : V → Bool) (i k : I) : ℕ :=
  ∑ s : Bool, if L.shore i (tip v a k s false) then bit (delta v a f k s) else 0

omit [DecidableEq V] in
theorem Selection.cut_boundary (L : Selection v x a) {i : I} (hi : L.r i ≠ i) :
    boundary v (L.shore i) = {L.r i,i} := by
  ext k
  simpa [boundary,Crosses] using L.ends hi k

theorem Selection.smaller (L : Selection v x a) (h : Frame v x)
    {i k : I} (hir : L.r i ≠ i) (hkr : L.r k ≠ k) (hki : k ≠ i)
    (hinside : L.shore i (tip v a k (L.opt k) false) = true) :
    (shoreSet L k).card < (shoreSet L i).card := by
  have hkrep : k ≠ L.r i := by
    intro he
    subst k
    exact hkr (L.fixed h i)
  have hcross : ¬ Crosses v (L.shore i) k := by
    rw [L.ends hir]
    exact not_or_intro hkrep hki
  have hotherInside : L.shore i (tip v a k (!(L.opt k)) false) = true := by
    calc
      L.shore i (tip v a k (!(L.opt k)) false) =
          view v (L.shore i) k (!(L.opt k),!(L.opt k)) := (L.rows i).diagonal _ _ _
      _ = view v (L.shore i) k (L.opt k,L.opt k) := by
        have hd := not_ne_iff.mp hcross
        cases ho : L.opt k
        · simpa [ho] using hd.symm
        · simpa [ho] using hd
      _ = L.shore i (tip v a k (L.opt k) false) := ((L.rows i).diagonal _ _ _).symm
      _ = true := hinside
  have hrep : L.r i = L.r k ∨ ¬ Partner v x (L.r i) (L.r k) := by
    by_cases he : L.r i = L.r k
    · exact Or.inl he
    right
    intro hp
    have heq := L.same hp
    rw [L.fixed h i,L.fixed h k] at heq
    exact he heq
  have hlam := h.row_laminar hir hkr (L.rep hir) (L.rep hkr) hrep
    (L.rows i) (L.rows k) (L.cut_boundary hir) (L.cut_boundary hkr)
    L.root (L.away i) (L.away k) (tip v a k (L.opt k) false) hinside
    (L.inside hkr)
  have hsub : shoreSet L k ⊆ shoreSet L i := by
    rcases hlam with hik | hki'
    · exfalso
      have := hik (tip v a k (!(L.opt k)) false) hotherInside
      rw [L.outside hkr] at this
      exact Bool.noConfusion this
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,hki' z (mem_filter.mp hz).2⟩
  have hproper : shoreSet L k ⊂ shoreSet L i := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
    intro he
    have hy : tip v a k (!(L.opt k)) false ∈ shoreSet L k := by
      rw [he]
      exact mem_filter.mpr ⟨mem_univ _,hotherInside⟩
    have hy' := (mem_filter.mp hy).2
    rw [L.outside hkr] at hy'
    exact Bool.noConfusion hy'
  exact card_lt_card hproper

theorem Selection.unmatched_zero (L : Selection v x a) (h : Point v x)
    (hn : 3 ≤ Fintype.card V) {D : V → Bool} {M : I → Bool}
    (st : State v x a D M) {f : V → Bool}
    (hu : ∀ u w, 1 ≤ x u w → f u = f w)
    (hm : ∀ i, M i = true → delta v a f i false = delta v a f i true)
    (hc : ∀ i, M i = false → delta v a f i (!(L.opt i)) = false)
    (hr : ∀ i, M i = false → L.r i = i → delta v a f i (L.opt i) = false) :
    ∀ i, M i = false → ∀ s, delta v a f i s = false := by
  by_contra hbad
  push_neg at hbad
  obtain ⟨i,hMi,s,hds⟩ := hbad
  have hiopt : delta v a f i (L.opt i) = true := by
    have hiother := hc i hMi
    cases ho : L.opt i <;> cases hs : s <;> simp_all
  let B := univ.filter fun k => M k = false ∧ delta v a f k (L.opt k) = true
  have hB : B.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hMi,hiopt⟩⟩
  obtain ⟨i,hiB,hminimal⟩ := exists_min_image B (fun k => (shoreSet L k).card) hB
  have hMi : M i = false := (mem_filter.mp hiB).2.1
  have hiopt : delta v a f i (L.opt i) = true := (mem_filter.mp hiB).2.2
  have hir : L.r i ≠ i := by
    intro he
    have := hr i hMi he
    simp_all
  have hMrep : M (L.r i) = false := by
    have he := st.series_equal h hn (L.rep hir)
    rw [he]
    exact hMi
  have hTi : rowTerm L f i i = 1 := by
    have hin := L.inside hir
    have hout := hc i hMi
    cases ho : L.opt i <;>
      simp [ho] at hin hiopt hout <;>
      simp_all [rowTerm,Fintype.sum_bool,bit]
  have hex : ∃ k, k ≠ i ∧ M k = false ∧
      delta v a f k (L.opt k) = true ∧
      L.shore i (tip v a k (L.opt k) false) = true := by
    by_contra hnone
    have hterm (k : I) (hki : k ≠ i) : Even (rowTerm L f i k) := by
      by_cases hMk : M k = true
      · have hkr : k ≠ L.r i := by
          intro he
          subst k
          simp_all
        have hcross : ¬ Crosses v (L.shore i) k := by
          rw [L.ends hir]
          exact not_or_intro hkr hki
        have hshore : L.shore i (tip v a k false false) =
            L.shore i (tip v a k true false) := by
          rw [(L.rows i).diagonal,(L.rows i).diagonal]
          exact not_ne_iff.mp hcross
        have hdelta := hm k hMk
        cases hs0 : L.shore i (tip v a k false false) <;>
          cases hs1 : L.shore i (tip v a k true false) <;>
          cases hd0 : delta v a f k false <;>
          cases hd1 : delta v a f k true <;>
          simp_all [rowTerm,Fintype.sum_bool,bit]
      · have hMk' : M k = false := Bool.eq_false_of_not_eq_true hMk
        have hout := hc k hMk'
        by_cases hop : delta v a f k (L.opt k) = true
        · have hside : L.shore i (tip v a k (L.opt k) false) ≠ true := by
            intro hside
            exact hnone ⟨k,hki,hMk',hop,hside⟩
          have hside' : L.shore i (tip v a k (L.opt k) false) = false := by
            cases he : L.shore i (tip v a k (L.opt k) false) <;> simp_all
          cases ho : L.opt k <;>
            simp_all [rowTerm,Fintype.sum_bool,bit]
        · have hop' : delta v a f k (L.opt k) = false := by
            cases he : delta v a f k (L.opt k) <;> simp_all
          cases ho : L.opt k <;>
            simp_all [rowTerm,Fintype.sum_bool,bit]
    have hrest : Even (∑ k ∈ univ.erase i, rowTerm L f i k) := by
      apply Finset.even_sum
      intro k hk
      exact hterm k (mem_erase.mp hk).1
    have hall := h.row_even hn (L.rows i) hu
    change Even (∑ k, rowTerm L f i k) at hall
    have hsum := sum_erase_add univ (fun k => rowTerm L f i k) (mem_univ i)
    rw [← hsum,Nat.even_add] at hall
    have hiEven := hall.mp hrest
    change Even (rowTerm L f i i) at hiEven
    rw [hTi] at hiEven
    exact Nat.not_even_one hiEven
  obtain ⟨k,hki,hMk,hkopt,hinside⟩ := hex
  have hkr : L.r k ≠ k := by
    intro he
    have := hr k hMk he
    simp_all
  have hkB : k ∈ B := mem_filter.mpr ⟨mem_univ _,hMk,hkopt⟩
  have hle := hminimal k hkB
  exact (Nat.not_lt_of_ge hle) (L.smaller h.toFrame hir hkr hki hinside)

#print axioms Selection.smaller
#print axioms Selection.unmatched_zero

end
end SquareAxes
