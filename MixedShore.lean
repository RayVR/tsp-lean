import SquareMinimal

/-!
# A cut with only one row that changes

Keep the colors in a minimum shore. Give each other city the color of the representative.
Only the boundary square can then change. Its contribution is at most one.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} {v : I × Bool × Bool → V}
    {x : V → V → ℝ} [Fintype V] [DecidableEq V]

private theorem share_of_row (c : Bool × Bool → Bool) (d s : Bool)
    (he : c (corner d s false) = c (corner d s true)) :
    share c ≤ 1 := by
  unfold share
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,fee,next]
  cases d <;> cases s <;> simp only [corner,↓reduceIte,Bool.false_eq_true] at he <;>
    cases h₀ : c (false,false) <;> cases h₁ : c (false,true) <;>
    cases h₂ : c (true,false) <;> cases h₃ : c (true,true) <;> norm_num [h₀,h₁,h₂,h₃] at he ⊢

variable [Fintype I] [DecidableEq I] {a : I → Bool}

/-- If only optional rows of other squares can change, the cut is constant. -/
theorem Selection.constant_of_one_row (L : Selection v x a) (h : Frame v x)
    {f : V → Bool} (hf : ∀ u w, Link v x u w → f u = f w)
    (ho : ∀ i p q, view v f i p ≠ view v f i q → L.r i ≠ i ∧
      f (tip v a i (L.opt i) false) ≠ f (tip v a i (L.opt i) true))
    (hnc : PathSubtour.Nonconstant f) : False := by
  classical
  let B := univ.filter fun i => ∃ p q, view v f i p ≠ view v f i q
  have hB : B.Nonempty := by
    by_contra h0
    have he (i : I) (p q) : view v f i p = view v f i q := by
      by_contra hn
      exact h0 ⟨i,mem_filter.mpr ⟨mem_univ _,p,q,hn⟩⟩
    have hcut := h.min_row_cut (a := a) ⟨hf,fun i p q _ => he i p q⟩ hnc
    simp [fun i => he i (false,false) (true,true)] at hcut
  obtain ⟨i,hi,hmin⟩ := exists_min_image B (fun k => (shoreSet L k).card) hB
  obtain ⟨p,q,hpq⟩ := (mem_filter.mp hi).2
  obtain ⟨hir,hopt⟩ := ho i p q hpq
  let color := view v f (L.r i) (false,false)
  let g := fun u => if L.shore i u then f u else color
  have hgl (u w) (he : Link v x u w) : g u = g w := by
    unfold g
    rw [(L.rows i).1 u w he,hf u w he]
  have hgr (p : Bool × Bool) : view v g (L.r i) p = color := by
    have he : view v f (L.r i) p = color := by
      by_contra hn
      exact (ho _ p _ hn).1 (L.fixed h i)
    change (if L.shore i _ then view v f (L.r i) p else color) = color
    simp only [he,ite_self]
  have hout (k) (hki : k ≠ i) (p q) : view v g k p = view v g k q := by
    by_cases hkr : k = L.r i
    · subst k
      rw [hgr,hgr]
    have hnc' : ¬ Crosses v (L.shore i) k := by
      rw [L.ends hir]
      exact not_or_intro hkr hki
    have hs (p) : L.shore i (v (k,p)) = L.shore i (tip v a k (L.opt k) false) :=
      ((L.rows i).constant_of_not_split k hnc' p).trans
        ((L.rows i).constant_of_not_split k hnc' (corner (a k) (L.opt k) false)).symm
    simp only [view,g,hs p,hs q]
    split
    · rename_i hi'
      by_contra hn
      have hr := (ho k p q hn).1
      have hk : k ∈ B := mem_filter.mpr ⟨mem_univ _,p,q,hn⟩
      exact (Nat.not_lt_of_ge (hmin k hk)) (L.smaller h hir hr hki hi')
    · rfl
  have hgs (s b : Bool) : g (tip v a i s b) =
      if L.shore i (tip v a i s false) then f (tip v a i s b) else color := by
    unfold g
    rw [(L.rows i).diagonal i s b,(L.rows i).diagonal i s false]
  have hne : PathSubtour.Nonconstant g := by
    refine ⟨tip v a i (L.opt i) false,tip v a i (L.opt i) true,?_⟩
    rw [hgs,hgs,L.inside hir,if_pos rfl,if_pos rfl]
    exact hopt
  have hirow : share (view v g i) ≤ 1 := by
    apply share_of_row _ (a i) (!(L.opt i))
    change g (tip v a i (!(L.opt i)) false) = g (tip v a i (!(L.opt i)) true)
    rw [hgs,hgs,L.outside hir]
    rfl
  have hp := h.price_ge hne
  rw [h.price_of_links hgl,sum_eq_single i] at hp
  · linarith
  · intro k _ hki
    have he (p) : fee (view v g k) p (next p) = 0 := by simp [fee,hout k hki p (next p)]
    simp [share,he]
  · simp

#print axioms Selection.constant_of_one_row

end
end SquareAxes
