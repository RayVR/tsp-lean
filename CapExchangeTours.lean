import PathExchanges

/-!
# One tour for each set of free path exchanges

The choice of mergers precedes all free exchanges. This order permits
exact count corrections that depend on the mergers in other rows.
-/

namespace RailBridge.Subdivision.Triangles.CapRow

open Finset CircuitSwitch TSPRealTours

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {R : Equiv.Perm (I × Bool)}

/-- For each row, one set of marked exchanges works for all the allowed
choices of disjoint unmarked exchanges. -/
theorem tours (d : CapRow R) (hR : ∀ p, p.1 ≠ (R p).1) (r : City I (n+2))
    (S : I → Finset ℕ) (hs : ∀ i, Spaced (S i))
    (hp : ∀ i, ∀ t ∈ S i, d.permits n i t) :
    ∃ F : Finset I, (∀ i ∈ F, d.merges i) ∧
      ∀ B : I → Finset ℕ, (∀ i, B i ⊆ S i) →
        ∃ l, IsTour r l ∧ ∀ c, (∀ u v, c u v = c v u) →
          pathCost c r l r = (∑ i, d.price c i) -
            (∑ i, if i ∈ F then shift R c i 0 else 0) +
            ∑ i, ∑ t ∈ B i, shift R c i t := by
  classical
  haveI : Nontrivial (City I (n+2)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have := rail_card r (by omega); omega)
  let M := univ.filter fun i => d.merges i
  let A := univ.sigma S
  let x := fun i : ↥M => four R n i.val 0 false
  let y := fun p : ↥A => four R n p.val.1 p.val.2 true
  have hx (i) : Function.Injective (x i) := four_injective hR _ (by omega) _
  have hy (p : ↥A) : Function.Injective (y p) :=
    four_injective hR _ (hp _ _ (mem_sigma.mp p.property).2).1 _
  have hbase := EdgeSum.sum (p := fun i c => d.price c i) (d.edges n hR)
  have hpos (c : City I (n+2) → City I (n+2) → ℝ) (hc : ∀ u v, c u v = c v u)
      (hn : ∀ u v, 0 ≤ c u v) :
      (∑ i, pairPrice (x i) false c) +
        (∑ p, (pairPrice (y p) false c + c (y p 0) (y p 2))) ≤ ∑ i, d.price c i := by
    have h1 (i) := (four_prices R c hc i 0).1
    have h2 (i t) := (four_prices R c hc i t).2.1
    simp only [x,y,h1,h2]
    rw [sum_coe_sort M (fun i => jump R c i 0 + jump R c i (0+1)),
      sum_coe_sort A (fun p => leg R c p.1 p.2 + leg R c p.1 (p.2+1) + leg R c p.1 (p.2+2))]
    unfold M A
    rw [sum_filter,sum_sigma,← sum_add_distrib]
    exact sum_le_sum fun i _ => d.fits i (hs i) (hp i) c hn
  have hcon (f) (hz : ∑ i, d.price (CircuitSwitch.cutCost f) i = 0)
      (hm : ∀ i, f (x i 0) = f (x i 2)) : ∀ u v, f u = f v := by
    apply d.join f hz
    exact fun i hi => hm ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨a,ha⟩ := hbase.exchange x y hx hy d.degree hpos hcon r
  let F := M.filter fun i => ∃ h : i ∈ M, a ⟨i,h⟩
  refine ⟨F,fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2,fun B hB => ?_⟩
  let b := fun p : ↥A => decide (p.val.2 ∈ B p.val.1)
  obtain ⟨l,hl,ho⟩ := ha b
  refine ⟨l,hl,fun c hc => ?_⟩
  have h1 (i) := (four_prices R c hc i 0).2.2.1
  have h2 (i t) := (four_prices R c hc i t).2.2.2
  have hma : (∑ i, if a i then pairDelta (x i) c else 0) =
      -(∑ i, if i ∈ F then shift R c i 0 else 0) := by
    have he (i : ↥M) : (a i = true) ↔ i.val ∈ F := by simp [F,i.property]
    simp only [x,h1,he]
    rw [sum_coe_sort M (fun i => if i ∈ F then -shift R c i 0 else 0),
      sum_ite_mem,inter_eq_right.mpr (filter_subset _ _),sum_neg_distrib,sum_ite_mem,univ_inter]
  have hfree : (∑ p, if b p then pairDelta (y p) c else 0) =
      ∑ i, ∑ t ∈ B i, shift R c i t := by
    simp only [y,h2,b,decide_eq_true_eq]
    rw [sum_coe_sort A (fun p => if p.2 ∈ B p.1 then shift R c p.1 p.2 else 0)]
    unfold A
    rw [sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [sum_ite_mem,inter_eq_right.mpr (hB i)]
  rw [ho c hc,hma,hfree,sub_eq_add_neg]

#print axioms tours

end RailBridge.Subdivision.Triangles.CapRow
