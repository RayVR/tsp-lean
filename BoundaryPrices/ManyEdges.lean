import BoundaryPrices.OneEdge

/-!
# Single-edge extraction on a clean six-edge cut

Partial rows supply parity and visibility on their own shore.
An arbitrary set of extra edges away from the boundary can then be reduced to one edge.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {I J X Y : Type} {f : X → Row E} {h : Y → Row E}
    {Z P : Finset E}

theorem Row.more (r : Row E) (Z : Finset E) (b : Bool) :
    (r.addEdges Z).edges b = r.edges b ∪ Z := by
  simp only [Row.edges,Row.addEdges,union_assoc]

omit [Fintype V] in
/-- Visibility fixes each label away from the root once its port values are fixed.
A trace that survives every single edge survives all the edges together. -/
theorem trace_all {z : Row E} {T : Finset E} (hv : Visible g u S (z.edges b) A)
    (ht : Trace g u S (z.edges b) A o T)
    (he : ∀ e ∈ Z, Trace g u S ((z.addEdges {e}).edges b) A o T) :
    Trace g u S ((z.addEdges Z).edges b) A o T := by
  obtain ⟨h1,h2,w,hw,hp⟩ := ht
  refine ⟨h1,h2,w,?_,hp⟩
  intro e hmem ha hb h3 h4
  rw [Row.more] at hmem
  rcases mem_union.mp hmem with hmem|hmem
  · exact hw e hmem ha hb h3 h4
  obtain ⟨_,_,v,hv',hp'⟩ := he e hmem
  rw [Row.more] at hv'
  have hzero := hv (fun i => w i ^^ v i)
    (fun a heq hx hy hu hu' => by
      dsimp only
      rw [hw a heq hx hy hu hu',hv' a (mem_union_left _ heq) hx hy hu hu'])
    (fun a heq => by
      have hb := (hp a heq).symm.trans (hp' a heq)
      dsimp only
      rw [Bool.eq_iff_iff.mpr hb]
      simp)
  have same (a : V) (ha : a ∈ S) (hu : a ≠ u) : w a = v a := by
    have hh := hzero a ha hu
    dsimp only at hh
    revert hh
    cases w a <;> cases v a <;> decide
  rw [same _ ha h3,same _ hb h4]
  exact hv' e (mem_union_right _ (mem_singleton_self _)) ha hb h3 h4

/-- At a clean six-edge cut, keep at most one of the new edges.
The claim applies even if the exterior bans all three splits. -/
theorem six_one_suffices (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (hz : ∀ e ∈ Z, e ∉ border g S) (i : X) (j : Y)
    (hval : Valid g u ((glue g S (f i) (h j)).addEdges Z)) :
    Valid g u (glue g S (f i) (h j)) ∨
      ∃ e ∈ Z, Valid g u ((glue g S (f i) (h j)).addEdges {e}) := by
  by_contra! hbad
  have h0 := mt (six_split_iff hu hd ha h4 ho hl hr i j).mpr hbad.1
  unfold Join.Compatible at h0
  push_neg at h0
  obtain ⟨k,hk,hk'⟩ := h0
  have h1 (e : E) (he : e ∈ Z) :
      Trace g u S (((f i).addEdges {e}).edges b) A o k.val ∧
      Trace g u Sᶜ (((h j).addEdges {e}).edges b) A o k.val := by
    have hne : ∀ a ∈ ({e} : Finset E), a ∉ border g S := by simpa using hz e he
    have hn := mt (six_add_iff hu hd ha h4 ho hl hr hne i j).mpr (hbad.2 e he)
    unfold Join.Compatible at hn
    push_neg at hn
    obtain ⟨t,ht,ht'⟩ := hn
    have heq := split_unique hu ha h4 ho hl i k t hk (trace_sub ht)
    subst t
    exact ⟨ht,ht'⟩
  have hl' := (hl i).1.2 b
  have hr' := (hr j).1.2 b
  have hact := (active_of_clean hd.2.2 hd.2.1 b).trans ha
  rw [(hl i).2.active,hact] at hl'
  rw [active_compl,(hr j).2.active,hact] at hr'
  exact (six_add_iff hu hd ha h4 ho hl hr hz i j).mp hval k
    (trace_all hl' hk (fun e he => (h1 e he).1)) (trace_all hr' hk' (fun e he => (h1 e he).2))

#print axioms trace_all
#print axioms six_one_suffices

variable [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ} {cap : E → ℝ}

/-- The extraction preserves both marginal laws and every upper bound on edge use.
This statement imposes no restriction on the colors at the root. -/
theorem six_extract (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (hP : ∀ e ∈ P, e ∉ border g S) :
    WithinCaps p q Prod.fst id
      (fun (x : X × Finset E) j => x.2 ⊆ P ∧
        Valid g u ((glue g S (f x.1) (h j)).addEdges x.2))
      (fun x _ e => if e ∈ x.2 then 1 else 0) cap ↔
    Routed p q (fun i j => Valid g u (glue g S (f i) (h j)))
      (fun i j e => e ∈ P ∧ Valid g u ((glue g S (f i) (h j)).addEdges {e})) cap := by
  simp only [Routed,withinCaps_iff,pays_iff]
  constructor
  · intro hR w hw a c hac
    apply hR w hw a c
    rintro ⟨i,Z⟩ j ⟨hs,hv⟩
    have hz : ∀ e ∈ Z, e ∉ border g S := fun e he => hP e (hs he)
    change a i + c j ≤ (fun e => if e ∈ Z then (1 : ℝ) else 0) ⬝ᵥ w
    simp only [dotProduct,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    rcases six_one_suffices hu hd ha h4 ho hl hr hz i j hv with ht|⟨e,he,ht⟩
    · have hh := hac (i,none) j ht
      simp [dotProduct] at hh
      exact hh.trans (sum_nonneg fun t _ => hw t)
    have hh := hac (i,some e) j ⟨hs he,ht⟩
    simp [dotProduct,ite_mul] at hh
    exact hh.trans (single_le_sum (fun t _ => hw t) he)
  intro hR w hw a c hac
  apply hR w hw a c
  rintro ⟨i,_|e⟩ j ht
  · change Valid g u (glue g S (f i) (h j)) at ht
    simpa [dotProduct] using hac (i,∅) j ⟨empty_subset _,by simpa [Row.addEdges] using ht⟩
  change e ∈ P ∧ _ at ht
  simpa [dotProduct,ite_mul] using hac (i,{e}) j ⟨singleton_subset_iff.mpr ht.1,ht.2⟩

#print axioms six_extract

end
end RailBridge.ShorePrice
