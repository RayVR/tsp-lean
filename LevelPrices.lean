import LevelRepair

/-!
# Price levels in a smallest obstruction

Use only the initial price values and zero.
A dense set of edges at a positive price gives a price decrease.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {w : E → ℝ} {C : Option V → (E → Bool) → ℝ}

omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem Away.interior {G : E → Option V × Option V} {Y : Finset E} (h : Away G none Y)
    (r : V) : Connected (interior G r) Y := by
  intro f hf i j
  refine h (Option.elim' false f) ?_ (some i) (some j) (by simp) (by simp)
  intro e he h1 h2
  have hh := hf e he
  cases hg : G e with
  | mk a b =>
    cases a <;> cases b <;>
      simp [RailBridge.Paired.interior,hg] at h1 h2 hh ⊢
    exact hh

omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem away_of_interior {r : V} {Y : Finset E}
    (h : Connected (interior g r) Y) : Away g none Y := by
  intro f hf
  have hall : ∀ i j, f (some i) = f (some j) := by
    apply h (fun i => f (some i))
    intro d hd
    have ha := hf d hd
    cases he : g d with
    | mk a b =>
      cases a <;> cases b <;> simp [interior,he] at ha ⊢
      exact ha
  rintro (_|i) (_|j) hi hj <;> try contradiction
  exact hall i j

theorem RootedPrices.to_open (hg : Quartic g) (h : RootedPrices g none) : OpenPrices g := by
  intro w hw C hC
  let D : Option V → (E → Bool) → ℝ := Option.elim' (fun _ => 0) C
  have hD (v) : StarPrice (star g v) (D v) := by
    cases v with
    | none => exact StarPrice.zero (hg.degree none)
    | some v => exact hC v
  obtain ⟨P,hP,hext⟩ := h w hw D hD rfl
  refine ⟨P,hP,?_⟩
  intro y hy
  obtain ⟨x,H,hx,hy',hh,hcost⟩ := hext y hy
  refine ⟨x,H,hx,hy',fun r b => (hh b).interior r,?_⟩
  simpa [Fintype.sum_option,D] using hcost

theorem PriceReply.raise {K F : Finset E} {t : ℝ} {r : V}
    (hw : ∀ e, 0 ≤ w e) (ht : 0 ≤ t)
    (hK : ∀ e ∈ K, t < w e) (hF : F ⊆ K)
    (hs : Spans (interior g r) (F ∪ univ.filter fun e => w e ≤ t) K)
    (hpay : 6 * (∑ e ∈ F, (w e - t)) ≤ ∑ e ∈ K, (w e - t))
    (h : PriceReply g none (lowerTo w K t) C) : PriceReply g none w C := by
  obtain ⟨P,hP,hext⟩ := h
  refine ⟨P,hP,?_⟩
  intro y hy
  obtain ⟨x,H,hx,he,hc,hcost⟩ := hext y hy
  obtain ⟨D,hD,hle⟩ := hs.lower hw ht hK hF hpay (fun b => (hc b).interior r)
  exact ⟨x,D,hx,he,fun b => away_of_interior (hD b),by linarith only [hle,hcost]⟩

/-- An obstruction also exists with the same state prices and sparse edge prices. -/
theorem sparse_failure (r : V) (hw : ∀ e, 0 ≤ w e) (hh : ¬ PriceReply g none w C) :
    ∃ q : E → ℝ, (∀ e, 0 ≤ q e) ∧ SparseLevels (interior g r) q ∧ ¬ PriceReply g none q C := by
  classical
  let L := insert 0 (univ.image w)
  let bad := (Fintype.piFinset fun _ : E => L).filter fun q => ¬ PriceReply g none q C
  have hin : w ∈ bad := mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr (fun e => mem_insert_of_mem (mem_image_of_mem w (mem_univ e))),hh⟩
  obtain ⟨q,hq,hmin⟩ := exists_min_image bad (fun q => ∑ e, q e) ⟨w,hin⟩
  obtain ⟨hval,hfail⟩ := mem_filter.mp hq
  have hL : ∀ e, q e ∈ L := Fintype.mem_piFinset.mp hval
  have hpos (s) (hs : s ∈ L) : 0 ≤ s := by
    rcases mem_insert.mp hs with rfl|hs
    · exact le_rfl
    obtain ⟨d,_,rfl⟩ := mem_image.mp hs
    exact hw d
  have hq0 (d) := hpos _ (hL d)
  refine ⟨q,hq0,?_,hfail⟩
  intro t ht K F hK hgt hF hs
  have htL : t ∈ L := by
    rcases mem_insert.mp ht with rfl|ht
    · exact mem_insert_self _ _
    obtain ⟨d,_,rfl⟩ := mem_image.mp ht
    exact hL d
  by_contra! hpay
  have hb : lowerTo q K t ∈ bad := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,fun h =>
      hfail (h.raise hq0 (hpos _ htL) hgt hF hs hpay)⟩
    intro d
    unfold lowerTo
    split
    · exact htL
    · exact hL _
  apply (not_lt.mpr (hmin _ hb))
  apply sum_lt_sum
  · intro e _
    unfold lowerTo
    split
    · exact (hgt e ‹_›).le
    · exact le_rfl
  · obtain ⟨d,hd⟩ := hK
    exact ⟨d,mem_univ _,by simpa [lowerTo,hd] using hgt d hd⟩

#print axioms sparse_failure

end
end RailBridge.Paired
