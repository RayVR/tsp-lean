import FlowBoundary
import RegularMatching

/-!
# Two values on each pair

Split each vertex into the marked pair and its complement.
The graph on the new vertices has degree two and the same bipartition.
A regular edge coloring gives the required flow.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq E] in
/-- Each edge has a unique incident vertex on a specified side. -/
private theorem side_end {b : V → Bool} (hb : ∀ e, b (g e).1 ≠ b (g e).2)
    (c : Bool) (e : E) :
    ∃ v : {v // b v = c}, ∀ w : {v // b v = c}, v = w ↔ e ∈ star g w := by
  by_cases he : b (g e).1 = c
  · refine ⟨⟨(g e).1,he⟩,fun w => ?_⟩
    have hn : (g e).2 ≠ w.val := fun h => hb e (by rw [h,w.property,he])
    simp [Subtype.ext_iff,star,hn]
  · have he' : b (g e).2 = c :=
      (show ∀ i j k : Bool, i ≠ j → i ≠ k → j = k by decide) _ _ _ (hb e) he
    refine ⟨⟨(g e).2,he'⟩,fun w => ?_⟩
    have hn : (g e).1 ≠ w.val := fun h => he (by rw [h,w.property])
    simp [Subtype.ext_iff,star,hn]

/-- A bipartite quartic graph has a balanced flow with different values on each marked pair. -/
theorem bipartite_marks (hg : Quartic g)
    (b : V → Bool) (hb : ∀ e, b (g e).1 ≠ b (g e).2)
    (A B : V → E)
    (hm : ∀ v, A v ∈ star g v ∧ B v ∈ star g v ∧ A v ≠ B v) :
    ∃ y : E → ZMod 2, Binary.Flow g y ∧
      (∀ v, y (A v) ≠ y (B v)) ∧
      ∀ v c, ((star g v).filter fun e => y e = c).card = 2 := by
  choose p hp using side_end hb
  let mark (v : V) (e : E) := decide (e ∈ ({A v,B v} : Finset E))
  let part (c : Bool) (e : E) := (p c e,mark (p c e) e)
  have hpart (c) (v : {v // b v = c}) (q) (e) :
      part c e = (v,q) ↔ e ∈ star g v ∧ mark v e = q := by
    rw [← hp c e v]
    simp only [part,Prod.mk.injEq]
    by_cases h : p c e = v <;> simp [h]
  have hdeg (c) (w : {v // b v = c} × Bool) :
      (univ.filter fun e => part c e = w).card = 2 := by
    obtain ⟨v,q⟩ := w
    have hsub : ({A v,B v} : Finset E) ⊆ star g v :=
      insert_subset (hm v).1 (singleton_subset_iff.mpr (hm v).2.1)
    cases q
    · have h : (univ.filter fun e => part c e = (v,false)) = star g v \ {A v,B v} := by
        ext e
        simp [hpart,mark]
      rw [h,card_sdiff hsub,hg.degree,card_pair (hm v).2.2]
    · have h : (univ.filter fun e => part c e = (v,true)) = ({A v,B v} : Finset E) := by
        ext e
        simp only [mem_filter,mem_univ,true_and,hpart,mark,decide_eq_true_eq]
        exact ⟨And.right,fun he => ⟨hsub he,he⟩⟩
      rw [h,card_pair (hm v).2.2]
  obtain ⟨k,hl,hr⟩ := CutParityLaw.regular_coloring 2 (part false) (part true)
    (hdeg false) (hdeg true)
  have hcell (v : V) (q : Bool) (i : Fin 2) :
      ∃! e, (e ∈ star g v ∧ mark v e = q) ∧ k e = i := by
    have h (c) (hc : b v = c) : ∃! e, part c e = (⟨v,hc⟩,q) ∧ k e = i := by
      cases c
      · exact hl _ _
      · exact hr _ _
    simpa only [hpart] using h (b v) rfl
  let y : E → ZMod 2 := k
  have hdeg' (v : V) (i : ZMod 2) : ((star g v).filter fun e => y e = i).card = 2 := by
    obtain ⟨e,⟨⟨he,heq⟩,hei⟩,hu⟩ := hcell v false i
    obtain ⟨d,⟨⟨hd,hdq⟩,hdi⟩,hw⟩ := hcell v true i
    have hne : e ≠ d := by rintro rfl; simp [heq] at hdq
    have hset : ((star g v).filter fun f => y f = i) = {e,d} := by
      ext f
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hf,hi⟩
        cases hq : mark v f
        · exact Or.inl (hu f ⟨⟨hf,hq⟩,hi⟩)
        · exact Or.inr (hw f ⟨⟨hf,hq⟩,hi⟩)
      · rintro (rfl|rfl)
        · exact ⟨he,hei⟩
        · exact ⟨hd,hdi⟩
    rw [hset,card_pair hne]
  refine ⟨y,?_,?_,hdeg'⟩
  · intro u
    rw [← Binary.star_boundary]
    refine sum_eq_zero fun v _ => ?_
    have hv : (∑ e ∈ star g v, y e) = 0 := by
      have h (e) : y e = if y e = 1 then 1 else 0 := by
        generalize y e = a
        fin_cases a <;> simp
      calc
        _ = ∑ e ∈ (star g v).filter (fun e => y e = 1), (1 : ZMod 2) := by
          rw [sum_filter]
          exact sum_congr rfl fun e _ => h e
        _ = 0 := by rw [sum_const, hdeg']; decide
    rw [hv, zero_mul]
  · intro v heq
    exact (hm v).2.2 ((hcell v true (k (A v))).unique
      ⟨⟨(hm v).1,by simp [mark]⟩,rfl⟩ ⟨⟨(hm v).2.1,by simp [mark]⟩,heq.symm⟩)

#print axioms bipartite_marks

end
end RailBridge.Paired
