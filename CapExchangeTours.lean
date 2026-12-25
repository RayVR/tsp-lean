import BridgeCuts

/-!
# One tour for each set of free path exchanges

The choice of mergers precedes all free exchanges. This order permits
exact count corrections that depend on the mergers in other rows.
-/

namespace RailBridge.Subdivision.Triangles.CapRow

open Finset CircuitSwitch TSPRealTours

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {R : Equiv.Perm (I × Bool)}

/-- Each bridge exchanges its two end steps for opposite shortcuts.
One set of marked exchanges works for all disjoint free exchanges. -/
theorem tours (d : CapRow R) (hR : ∀ p, p.1 ≠ (R p).1) (r : City I (n+2))
    (T : Finset (I × Bool))
    (hjoin : Minimal (fun U => Connected (fun p => (p.1,(R p).1))
      ((univ.filter fun p => d.x p + d.y p = 1) ∪ U)) T)
    (ht : ∀ p ∈ ends R T, d.y p = 0) (hd : ∀ p ∈ T, R p ∉ T)
    (S : I → Finset ℕ) (hs : ∀ i, Spaced (S i))
    (hp : ∀ i, ∀ t ∈ S i, d.freeAt T n i t) :
    ∃ F : Finset I, (∀ i ∈ F, d.merges i) ∧
      ∀ B : I → Finset ℕ, (∀ i, B i ⊆ S i) →
        ∃ l, IsTour r l ∧ ∀ c, (∀ u v, c u v = c v u) →
          pathCost c r l r = (∑ i, d.price c i) -
            (∑ i, if i ∈ F then shift R c i 0 else 0) +
            (∑ p ∈ T, pairDelta (bridgeSite R n p) c) +
            ∑ i, ∑ t ∈ B i, shift R c i t := by
  classical
  haveI : Nontrivial (City I (n+2)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have := rail_card r (by omega); omega)
  let M := univ.filter fun i => d.merges i
  let A := univ.sigma S
  let x : ↥M ⊕ ↥T → Fin 4 → City I (n+2) :=
    Sum.elim (fun i => four R n i.val 0 false) (fun p => bridgeSite R n p.val)
  let y := fun p : ↥A => four R n p.val.1 p.val.2 true
  have hx (i) : Function.Injective (x i) := by
    rcases i with i | p
    · exact four_injective hR _ (by omega) _
    exact bridgeSite_injective hR _
  have hy (p : ↥A) : Function.Injective (y p) :=
    four_injective hR _ (hp _ _ (mem_sigma.mp p.property).2).1.1 _
  have hbase := EdgeSum.sum (p := fun i c => d.price c i) (d.edges n hR)
  have hpos (c : City I (n+2) → City I (n+2) → ℝ) (hc : ∀ u v, c u v = c v u)
      (hn : ∀ u v, 0 ≤ c u v) :
      (∑ i, pairPrice (x i) false c) +
        (∑ p, (pairPrice (y p) false c + c (y p 0) (y p 2))) ≤ ∑ i, d.price c i := by
    have h1 (i) := (four_prices R c hc i 0).1
    have h2 (i t) := (four_prices R c hc i t).2.1
    simp only [Fintype.sum_sum_type,x,y,Sum.elim_inl,Sum.elim_inr,h1,h2]
    rw [sum_coe_sort M (fun i => jump R c i 0 + jump R c i (0+1)),
      sum_coe_sort T (fun p => pairPrice (bridgeSite R n p) false c),
      sum_coe_sort A (fun p => leg R c p.1 p.2 + leg R c p.1 (p.2+1) + leg R c p.1 (p.2+2))]
    unfold M A
    rw [sum_filter,sum_sigma,add_assoc,add_comm (∑ p ∈ T, _)]
    exact d.fits_bridges T ht hd hs hp c hc hn
  have hcon (f) (hz : ∑ i, d.price (CircuitSwitch.cutCost f) i = 0)
      (hm : ∀ i, f (x i 0) = f (x i 2)) : ∀ u v, f u = f v := by
    apply d.join f hz
    · exact fun i hi => hm (.inl ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    intro g hi hg
    apply hjoin.1 g
    intro p hh
    rcases mem_union.mp hh with hh | hh
    · exact hg p (mem_filter.mp hh).2
    exact (hi p).symm.trans ((hm (.inr ⟨p,hh⟩)).trans (hi (R p)))
  obtain ⟨a,ha⟩ := hbase.exchange x y hx hy d.degree hpos hcon r
  let F := M.filter fun i => ∃ h : i ∈ M, a (.inl ⟨i,h⟩)
  let U := T.filter fun p => ∃ h : p ∈ T, a (.inr ⟨p,h⟩)
  have hf (i) (hi : i ∈ F) : d.merges i := (mem_filter.mp (mem_filter.mp hi).1).2
  have hma (c) (hc : ∀ u v, c u v = c v u) :
      (∑ i, if a i then pairDelta (x i) c else 0) =
      -(∑ i, if i ∈ F then shift R c i 0 else 0) + ∑ p ∈ U, pairDelta (bridgeSite R n p) c := by
    have h1 (i) := (four_prices R c hc i 0).2.2.1
    have he (i : ↥M) : (a (.inl i) = true) ↔ i.val ∈ F := by simp [F,i.property]
    have he' (i : ↥T) : (a (.inr i) = true) ↔ i.val ∈ U := by simp [U,i.property]
    simp only [Fintype.sum_sum_type,x,Sum.elim_inl,Sum.elim_inr,h1,he,he']
    rw [sum_coe_sort M (fun i => if i ∈ F then -shift R c i 0 else 0),
      sum_coe_sort T (fun p => if p ∈ U then pairDelta (bridgeSite R n p) c else 0),
      sum_ite_mem,inter_eq_right.mpr (filter_subset _ _),sum_neg_distrib,
      sum_ite_mem,inter_eq_right.mpr (filter_subset _ _),sum_ite_mem,univ_inter]
  have hu : T = U := by
    apply hjoin.eq_of_ge _ (filter_subset _ _)
    obtain ⟨l,hl,ho⟩ := ha (fun _ => false)
    have ht' (p) (h : p ∈ ends R U) : d.y p = 0 := ht p (by
      rw [mem_ends] at h ⊢
      exact h.imp (fun a => (mem_filter.mp a).1) (fun a => (mem_filter.mp a).1))
    intro g hg
    apply d.single_or_bridge ht' hf hl _ g
    · exact fun p h => hg p (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    · exact fun p h => hg p (mem_union_right _ h)
    intro c hc
    simpa only [hma c hc,Bool.false_eq_true,if_false,sum_const_zero,add_zero,
      sub_eq_add_neg,add_assoc] using ho c hc
  refine ⟨F,hf,fun B hB => ?_⟩
  let b := fun p : ↥A => decide (p.val.2 ∈ B p.val.1)
  obtain ⟨l,hl,ho⟩ := ha b
  refine ⟨l,hl,fun c hc => ?_⟩
  have h2 (i t) := (four_prices R c hc i t).2.2.2
  have hfree : (∑ p, if b p then pairDelta (y p) c else 0) =
      ∑ i, ∑ t ∈ B i, shift R c i t := by
    simp only [y,h2,b,decide_eq_true_eq]
    rw [sum_coe_sort A (fun p => if p.2 ∈ B p.1 then shift R c p.1 p.2 else 0)]
    unfold A
    rw [sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [sum_ite_mem,inter_eq_right.mpr (hB i)]
  rw [ho c hc,hma c hc,← hu,hfree,sub_eq_add_neg,← add_assoc]

#print axioms tours

end RailBridge.Subdivision.Triangles.CapRow
