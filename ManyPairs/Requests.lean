import ManyPairs.LocalCost
import ManyPairs.CutLinks

/-!
# Pairs that require a higher edge frequency

A pair in a cut with three edges requires a higher frequency on the third.
A pair that forms a cut of its own has four units at its center.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {L : Finset (SearchGroup V E)} {D : Finset E}
    {y : E → ℝ}

open RailFold

omit [Fintype V] in
theorem cut_pair_mass
    (hd : ∀ v, (star g v).card ≤ 4)
    (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ cross g y f) (v : V)
    (hv : 3 ≤ (star g v).card)
    (M : Finset E) (hm : M ⊆ star g v) (hM : M.card = 2)
    (f : V → Bool)
    (hf : (univ.filter fun a => f (g a).1 ≠ f (g a).2) = M) :
    (∑ e ∈ star g v, y e) = 4 := by
  have htop : ∑ e ∈ star g v, y e ≤ (4 : ℝ) := by
    have hu := sum_le_sum (s := star g v) (fun e _ => (hy e).2)
    simpa using hu.trans (show (∑ _e ∈ star g v, (1 : ℝ)) ≤ 4 by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hd v)
  refine le_antisymm htop ?_
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < M.card by omega)
  rw [← hf] at he
  have h₁ := hc f ⟨_,_,(mem_filter.mp he).2⟩
  obtain ⟨d,hd'⟩ := card_pos.mp (show 0 < (star g v \ M).card by
    rw [card_sdiff hm]
    omega)
  have hde : f (g d).1 = f (g d).2 := by
    by_contra hn
    exact (mem_sdiff.mp hd').2 (hf ▸ mem_filter.mpr ⟨mem_univ d,hn⟩)
  have hds : decide ((g d).1 = v) ≠ decide ((g d).2 = v) :=
    (mem_filter.mp (mem_sdiff.mp hd').1).2
  have h₂ := hc (fun i => f i ^^ decide (i = v)) ⟨(g d).1,(g d).2,by
    dsimp only
    rw [hde]
    cases f (g d).2 <;> simpa using hds⟩
  have hz : (∑ e ∈ univ \ star g v, if f (g e).1 ≠ f (g e).2 then y e else 0) = 0 := by
    refine sum_eq_zero fun a ha => if_neg fun hn => ?_
    exact (mem_sdiff.mp ha).2 (hm (hf ▸ mem_filter.mpr ⟨mem_univ a,hn⟩))
  have hs := cross_vertex_flip (g := g) (y := y) f v
  rw [hz] at hs
  linarith

#print axioms cut_pair_mass

/-- A pair can require at most one nonunit edge. A large group away from
the root requires none. Groups with four units can use a doubled link. -/
theorem SearchGroups.pair_requests
    (h : SearchGroups g r (univ.erase r) L)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card ≤ 4)
    (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ RailFold.cross g y f)
    (hroot : 3 ≤ (star g r).card)
    (hq : SearchQuota g r L D) {A : Finset E} (hA : A ⊆ D)
    (hr : (star g r).card = 3 → A = ∅)
    (M : ↥(L.filter fun c => 2 ≤ c.edges.card) → Finset E)
    (hm : ∀ j, M j ⊆ star g j.val.center \ D ∧ (M j).card = 2) :
    ∃ (Q : ↥(L.filter fun c => 2 ≤ c.edges.card) → Finset E) (I : Finset ↥(L.filter fun c => 2 ≤ c.edges.card)),
      (∀ j, (Q j).card ≤ 1) ∧
      (∀ j, ∀ e ∈ Q j, 2 * (1 - y e) ≤ (∑ a ∈ star g j.val.center, y a) - 2) ∧
      (∀ j, j.val.center ≠ r → 3 ≤ j.val.edges.card → Q j = ∅) ∧
      (∀ j ∈ I, (∑ a ∈ star g j.val.center, y a) = 4 ∧ Q j = ∅) ∧
      (∀ j, j ∉ I → ∀ f : V → Bool,
        (univ.filter fun a => f (g a).1 ≠ f (g a).2) ≠ M j) ∧
      ∀ j, j ∉ I → ∀ e ∈ A, e ∉ M j → ∀ f : V → Bool,
        (univ.filter fun a => f (g a).1 ≠ f (g a).2) = insert e (M j) →
        y e = 1 ∨ e ∈ Q j := by
  let J := L.filter fun c => 2 ≤ c.edges.card
  let I := univ.filter fun j : ↥J => (∑ a ∈ star g j.val.center, y a) = 4
  let Q (j : ↥J) := A.filter fun e => j ∉ I ∧ y e ≠ 1 ∧ e ∉ M j ∧
    ∃ f : V → Bool, (univ.filter fun a => f (g a).1 ≠ f (g a).2) = insert e (M j) ∧
      ∃ x z, x ≠ j.val.center ∧ z ≠ j.val.center ∧ f x ≠ f z
  refine ⟨Q,I,?_,?_,?_,?_,?_,?_⟩
  · intro j
    refine card_le_one.mpr fun e he d hd' => ?_
    obtain ⟨_,_,hne,hen,f,hf,_⟩ := mem_filter.mp he
    obtain ⟨_,_,_,hdn,t,ht,_⟩ := mem_filter.mp hd'
    exact (same_pair_thirds hy hc (M j) hen hdn f t hf ht).resolve_right hne
  · intro j e he
    obtain ⟨_,_,_,_,f,hf,ha⟩ := mem_filter.mp he
    exact three_cut_star_deficit hy hc f j.val.center (M j)
      ((hm j).1.trans sdiff_subset) e hf ha
  · intro j hj hlarge
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨e,he⟩
    obtain ⟨ha,_,_,hen,f,hf,_⟩ := mem_filter.mp he
    exact cut_ne_insert_high_pair_nonroot h hl hq hd (mem_filter.mp j.property).1
      hj hlarge (hm j).1 (hm j).2 (hA ha) hen f hf
  · intro j hj
    refine ⟨(mem_filter.mp hj).2,not_nonempty_iff_eq_empty.mp ?_⟩
    rintro ⟨e,he⟩
    exact (mem_filter.mp he).2.1 hj
  · intro j hj f hf
    obtain ⟨hjL,hs⟩ := mem_filter.mp j.property
    have hdeg : 3 ≤ (star g j.val.center).card := by
      by_cases heq : j.val.center = r
      · rwa [heq]
      obtain ⟨_,_,he⟩ := h.parent_outside hjL (mem_erase.mpr ⟨heq,mem_univ _⟩)
      have hpos := card_pos.mpr
        (show (star g j.val.center \ j.val.edges).Nonempty from ⟨_,he⟩)
      rw [card_sdiff (h.incident j.val hjL).2] at hpos
      omega
    exact hj (mem_filter.mpr ⟨mem_univ _,cut_pair_mass hd hy hc _ hdeg
      (M j) ((hm j).1.trans sdiff_subset) (hm j).2 f hf⟩)
  intro j hj e he hen f hf
  by_cases hunit : y e = 1
  · exact Or.inl hunit
  refine Or.inr (mem_filter.mpr ⟨he,hj,hunit,hen,f,hf,?_⟩)
  by_contra! hconst
  obtain ⟨hjL,hs⟩ := mem_filter.mp j.property
  exact h.no_low_third hl hq hA hr _ hjL hs (M j) (hm j).2 e he hen f
    (fun x z hx hz => hconst x z hx hz) hf

#print axioms SearchGroups.pair_requests

end
end RailBridge.Paired
