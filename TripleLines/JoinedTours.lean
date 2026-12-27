import TripleLines.Price
import Mathlib.Logic.Equiv.Fintype

/-!
# Twelve tours after a join on six links

Use a coloring on one side. The other side can use independent
complementary pairs. With proper colorings on the two sides,
every bijection of the two triples works in either order at each edge.
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

open TSPRealTours FractionalCuts

variable {V W E F : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    {g : E ⊕ Fin 3 → V × V} {k : E ⊕ Fin 3 → Fin 4}
    {h : F → W × W} {a : Fin 3 → W × W} {r : Fin 3 → F → Bool}
    {d : F ⊕ Fin 3 → Fin 4}
variable [DecidableEq V] [DecidableEq E] [DecidableEq W] [DecidableEq F]

omit [DecidableEq V] [DecidableEq E] [DecidableEq W] [DecidableEq F] in
theorem join_regular
    (hg : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ v, q v)
    (hh : ∀ q : W → ℕ, (∑ e, (q (Sum.elim h a e).1 + q (Sum.elim h a e).2)) = 4 * ∑ w, q w)
    (f : V ⊕ W → ℕ) :
    (∑ e, (f (extend g h a e).1 + f (extend g h a e).2)) = 4 * ∑ x, f x := by
  have ha := hg (f ∘ Sum.inl)
  have hb := hh (f ∘ Sum.inr)
  simp only [Function.comp_apply] at ha hb
  rw [Fintype.sum_sum_type f,mul_add,← ha,← hb]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Function.comp_apply,
    extend,Sum.elim_inl,Sum.elim_inr,side,Bool.false_eq_true,↓reduceIte]
  simp only [sum_add_distrib]
  omega

/-- The active links can have any pairing on either side. -/
theorem WideTriples.join_twelve
    (hw : WideTriples g k) (hp : Proper g k)
    (hk : Function.Injective (fun i => k (.inr i))) (hs : spread g) (h6 : SixCuts g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg' : Quartic (Sum.elim h a))
    (hb : SixRows (Sum.elim h a) (fun j => Sum.elim (r j) (ports (cut k) j)))
    (hs' : spread (Sum.elim h a)) (h6' : SixCuts (Sum.elim h a))
    (hl' : ∀ e, (Sum.elim h a e).1 ≠ (Sum.elim h a e).2)
    (o : V ⊕ W) :
    SubtourFeasible (graphPoint 4 (extend g h a)) ∧
    ∃ l : Fin 2 × Fin 3 × Bool → List (V ⊕ W), (∀ i, IsTour o (l i)) ∧
      ∀ c : V ⊕ W → V ⊕ W → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c o (l i) o) / 12 ≤ 4 / 3 * objective c (graphPoint 4 (extend g h a)) := by
  classical
  haveI : Nontrivial (V ⊕ W) :=
    ⟨.inl (g (.inr 0)).1,.inr (a 0).1,by simp⟩
  have ht := Reserve.rows (hw.reserve hp (g (.inr 0)).1) (hw.quartic hp) hp
  have he := join_even ht hb
  have hc := budget_cuts he (hw.join_budget hp hk hs h6 hb hs' h6')
  have hall := connected_of_four_cuts hc
  refine ⟨graphPoint_feasible 4 (by decide) _ (extend_loopless hl (fun e => hl' (.inl e)) a)
    (join_regular ((hw.quartic hp).regular hl) (hg'.regular hl')) hc,?_⟩
  let X (i : Fin 3 × Bool) := color (extendRows (cut k) r i.1) i.2
  have hz (P : Finset (E ⊕ Fin 3 × Bool ⊕ F)) :
      2 * (∑ i, repairRank (extend g h a) (X i) P) ≤ ∑ _e ∈ P, 1 := by
    choose f hf hd using fun i => repair_rank_labels hall (X i) P
    have hbound := hw.join_budget hp hk hs h6 hb hs' h6' P f hf
    simpa only [deficit,hd,sum_const,smul_eq_mul,mul_one] using hbound
  obtain ⟨L,hL,hcost⟩ := paired_tours hall he o 2 (fun _ => 1) hz
  refine ⟨L,hL,fun c cs cz cn ct => ?_⟩
  have hcost' := hcost c cs cz cn ct
  rw [← mul_sum] at hcost'
  rw [graphPoint_cost _ _ _ cs]
  push_cast at hcost'
  linarith only [hcost']

#print axioms WideTriples.join_twelve

private theorem align_colors (x y : Fin 3 → Fin 4) (hx : Function.Injective x)
    (hy : Function.Injective y) : ∃ π : Equiv.Perm (Fin 4), ∀ i, π (x i) = y i := by
  classical
  let p := (Equiv.ofInjective x hx).symm.trans (Equiv.ofInjective y hy)
  refine ⟨p.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem p _ (show x i ∈ Set.range x from ⟨i,rfl⟩)]
  simp [p]

omit [Fintype E] [DecidableEq E] in
private theorem aligned_rows (hw : WideTriples (Sum.elim h a) d)
    (hp : Proper (Sum.elim h a) d) (hd : Function.Injective (fun i => d (.inr i)))
    (hk : Function.Injective (fun i => k (.inr i))) :
    ∃ r : Fin 3 → F → Bool, SixRows (Sum.elim h a) (fun j => Sum.elim (r j) (ports (cut k) j)) := by
  obtain ⟨π,hπ⟩ := align_colors _ _ hd hk
  have ht : WideTriples (Sum.elim h a) (π ∘ d) := by
    intro z
    obtain ⟨w,rfl⟩ := π.surjective z
    simpa only [Function.comp_apply,ne_eq,π.injective.eq_iff] using hw w
  have hp' : Proper (Sum.elim h a) (π ∘ d) := by
    intro v
    obtain ⟨x,hx,hs,hc⟩ := hp v
    refine ⟨x ∘ π.symm,hx.comp π.symm.injective,?_,fun i => ?_⟩
    · rw [← image_image,image_univ_of_surjective π.symm.surjective,hs]
    simp [hc]
  refine ⟨fun j e => cut (π ∘ d) j (.inl e),?_⟩
  have he : (fun j => Sum.elim (fun e => cut (π ∘ d) j (.inl e)) (ports (cut k) j)) =
      cut (π ∘ d) := by
    funext j e
    cases e with
    | inl e => rfl
    | inr i => simp [ports,cut,hπ i]
  rw [he]
  exact Reserve.rows (ht.reserve hp' (a 0).1) (ht.quartic hp') hp'

/-- Each graph has its own proper coloring. Number the three removed edges
on each side in any order. The endpoint order on every edge is arbitrary. -/
theorem WideTriples.six_link_tours
    (hw : WideTriples g k) (hp : Proper g k)
    (hk : Function.Injective (fun i => k (.inr i))) (hs : spread g) (h6 : SixCuts g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw' : WideTriples (Sum.elim h a) d) (hp' : Proper (Sum.elim h a) d)
    (hd : Function.Injective (fun i => d (.inr i)))
    (hs' : spread (Sum.elim h a)) (h6' : SixCuts (Sum.elim h a))
    (hl' : ∀ e, (Sum.elim h a e).1 ≠ (Sum.elim h a e).2)
    (o : V ⊕ W) :
    SubtourFeasible (graphPoint 4 (extend g h a)) ∧
    ∃ l : Fin 2 × Fin 3 × Bool → List (V ⊕ W), (∀ i, IsTour o (l i)) ∧
      ∀ c : V ⊕ W → V ⊕ W → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c o (l i) o) / 12 ≤ 4 / 3 * objective c (graphPoint 4 (extend g h a)) := by
  obtain ⟨r,hr⟩ := aligned_rows hw' hp' hd hk
  exact hw.join_twelve hp hk hs h6 hl (hw'.quartic hp') hr hs' h6' hl' o

#print axioms WideTriples.six_link_tours

end
end RailBridge.PairRank
