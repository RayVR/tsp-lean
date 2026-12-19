import PortOrientation
import SplitSuffices

/-!
# Split covers on unordered four-regular multigraphs

The split cover can use unordered edges directly. A balanced incidence
orientation transports this predicate to the rotation predicate.
-/

namespace RailBridge.Subdivision

open Finset LineCore

noncomputable section

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

/-- The edges incident with one prescribed port. -/
def portEdges (g : E → (I × Bool) × (I × Bool)) (p : I × Bool) : Finset E :=
  univ.filter fun e => (g e).1 = p ∨ (g e).2 = p

/-- The four edges incident with the two ports of one label. -/
def labelEdges (g : E → (I × Bool) × (I × Bool)) (i : I) : Finset E :=
  portEdges g (i, false) ∪ portEdges g (i, true)

/-- A split cover stated without an orientation or a port permutation. -/
def UnorderedSplitCover (g : E → (I × Bool) × (I × Bool)) (k : ℕ) : Prop :=
  ∃ f : Fin (3 * k) → E → ℕ,
    (∀ j i, Even (∑ e ∈ labelEdges g i, f j e)) ∧
    (∀ i, 2 * k ≤
      (univ.filter fun j => Odd (∑ e ∈ portEdges g (i, false), f j e)).card) ∧
    (∀ j, Connected (fun e => ((g e).1.1, (g e).2.1))
      (univ.filter fun e => 0 < f j e)) ∧
    (∀ j e, f j e ≤ 2) ∧
    ∀ e, (∑ j, f j e) ≤ 2 * k

/-- Every nonconstant label cut crosses at least four unordered edges. -/
def UnorderedFour (g : E → (I × Bool) × (I × Bool)) : Prop :=
  ∀ h : I → Bool, PathSubtour.Nonconstant h →
    4 ≤ (univ.filter fun e => h (g e).1.1 ≠ h (g e).2.1).card

/-- An edge equivalence transports every fixed-multiplicity split cover. -/
theorem unordered_split_cover_iff {k : ℕ}
    (g : E → (I × Bool) × (I × Bool))
    (R : Equiv.Perm (I × Bool)) (φ : E ≃ I × Bool)
    (hφ : ∀ e, s(φ e, R (φ e)) = s((g e).1, (g e).2)) :
    UnorderedSplitCover g k ↔ SplitCover R k := by
  have hedge (e : E) (p : I × Bool) :
      e ∈ portEdges g p ↔ φ e ∈ side R p := by
    rw [LineCore.mem_side]
    simp only [portEdges, mem_filter, mem_univ, true_and]
    rcases Sym2.eq_iff.mp (hφ e) with h | h
    · rw [← h.1, ← h.2]
    · rw [← h.1, ← h.2]
      tauto
  have hport (p : I × Bool) : (portEdges g p).image φ = side R p := by
    ext q
    constructor
    · rintro hq
      obtain ⟨e, he, rfl⟩ := mem_image.mp hq
      exact (hedge e p).mp he
    · intro hq
      refine mem_image.mpr ⟨φ.symm q, ?_, φ.apply_symm_apply q⟩
      exact (hedge (φ.symm q) p).mpr (by simpa using hq)
  have hlabel (i : I) : (labelEdges g i).image φ = incident R i := by
    rw [labelEdges, image_union, hport, hport]
    ext q
    simp only [mem_union, LineCore.mem_side, incident, mem_filter, mem_univ, true_and]
    obtain ⟨a, b⟩ := q
    rcases hRq : R (a, b) with ⟨c, d⟩
    cases b <;> cases d <;> simp [hRq, or_comm]
  have hsum (S : Finset E) (F : E → ℕ) :
      (∑ e ∈ S, F e) = ∑ p ∈ S.image φ, F (φ.symm p) := by
    rw [sum_image]
    · simp
    · exact fun _ _ _ _ h => φ.injective h
  have hconn (S : Finset E) :
      Connected (fun e => ((g e).1.1, (g e).2.1)) S ↔ Connected
      (fun p => (p.1, (R p).1)) (S.image φ) := by
    constructor
    · intro h f hf i j
      apply h f
      intro e he
      have hh := hf (φ e) (mem_image.mpr ⟨e, he, rfl⟩)
      change f (φ e).1 = f (R (φ e)).1 at hh
      change f (g e).1.1 = f (g e).2.1
      rcases Sym2.eq_iff.mp (hφ e) with hsame | hswap
      · rw [hsame.2, hsame.1] at hh
        exact hh
      · rw [hswap.2, hswap.1] at hh
        exact hh.symm
    · intro h f hf i j
      apply h f
      intro p hp
      obtain ⟨e, he, rfl⟩ := mem_image.mp hp
      have hh := hf e he
      change f (g e).1.1 = f (g e).2.1 at hh
      change f (φ e).1 = f (R (φ e)).1
      rcases Sym2.eq_iff.mp (hφ e) with hsame | hswap
      · rw [hsame.2, hsame.1]
        exact hh
      · rw [hswap.2, hswap.1]
        exact hh.symm
  constructor
  · rintro ⟨f, heven, hodd, hconnected, hsmall, hbudget⟩
    let F : Fin (3 * k) → I × Bool → ℕ := fun j p => f j (φ.symm p)
    refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
    · intro j i
      rw [← hlabel i, ← hsum]
      simpa [F] using heven j i
    · intro i
      have hs (j) : (∑ p ∈ side R (i, false), F j p) =
          ∑ e ∈ portEdges g (i, false), f j e := by
        rw [← hport, ← hsum]
      simpa only [OddQuota, hs] using hodd i
    · intro j
      have hs : (univ.filter fun p => 0 < F j p) =
          (univ.filter fun e => 0 < f j e).image φ := by
        ext p
        constructor
        · intro hp
          refine mem_image.mpr ⟨φ.symm p, ?_, φ.apply_symm_apply p⟩
          simpa [F] using hp
        · rintro hp
          obtain ⟨e, he, rfl⟩ := mem_image.mp hp
          simpa [F] using he
      rw [hs, ← hconn]
      exact hconnected j
    · intro j p
      exact hsmall j (φ.symm p)
    · intro p
      exact hbudget (φ.symm p)
  · rintro ⟨F, heven, hodd, hconnected, hsmall, hbudget⟩
    let f : Fin (3 * k) → E → ℕ := fun j e => F j (φ e)
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · intro j i
      rw [hsum, hlabel]
      simpa [f] using heven j i
    · intro i
      have hs (j) : (∑ e ∈ portEdges g (i, false), f j e) =
          ∑ p ∈ side R (i, false), F j p := by
        rw [hsum, hport]
        simp [f]
      simpa only [OddQuota, hs] using hodd i
    · intro j
      have hs : (univ.filter fun e => 0 < f j e).image φ =
          univ.filter fun p => 0 < F j p := by
        ext p
        constructor
        · rintro hp
          obtain ⟨e, he, rfl⟩ := mem_image.mp hp
          simpa [f] using he
        · intro hp
          refine mem_image.mpr ⟨φ.symm p, ?_, φ.apply_symm_apply p⟩
          simpa [f] using hp
      rw [hconn, hs]
      exact hconnected j
    · intro j e
      exact hsmall j (φ e)
    · intro e
      exact hbudget (φ e)

/-- The two tests are equivalent for each common condition on the multiplicity. -/
theorem split_iff_unordered (P : ℕ → Prop) :
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (R : Equiv.Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      (∀ h : I → Bool, PathSubtour.Nonconstant h →
        4 ≤ (univ.filter fun p : I × Bool => h p.1 ≠ h (R p).1).card) →
      ∃ k, P k ∧ SplitCover R k) ↔
    (∀ (I E : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype E] [DecidableEq E]
      (g : E → (I × Bool) × (I × Bool)),
      (∀ e, (g e).1.1 ≠ (g e).2.1) →
      (∀ p : I × Bool, (portEdges g p).card = 2) →
      UnorderedFour g → ∃ k, P k ∧ UnorderedSplitCover g k) := by
  constructor
  · intro h I E _ _ _ _ _ g hloop hdegree hfour
    obtain ⟨R, φ, hφ⟩ := RailBridge.port_orientation g hloop hdegree
    have hR (p : I × Bool) : p.1 ≠ (R p).1 := by
      let e := φ.symm p
      have hp : φ e = p := φ.apply_symm_apply p
      rw [← hp]
      rcases Sym2.eq_iff.mp (hφ e) with hs | hs
      · rw [hs.2, hs.1]
        exact hloop e
      · rw [hs.2, hs.1]
        exact (hloop e).symm
    have hcut (a : I → Bool) :
        (univ.filter fun e => a (g e).1.1 ≠ a (g e).2.1).image φ =
          univ.filter fun p => a p.1 ≠ a (R p).1 := by
      ext p
      constructor
      · rintro hp
        obtain ⟨e, he, rfl⟩ := mem_image.mp hp
        have hg := (mem_filter.mp he).2
        simp only [mem_filter, mem_univ, true_and]
        change a (g e).1.1 ≠ a (g e).2.1 at hg
        change a (φ e).1 ≠ a (R (φ e)).1
        rcases Sym2.eq_iff.mp (hφ e) with hs | hs
        · rw [hs.2, hs.1]
          exact hg
        · rw [hs.2, hs.1]
          exact hg.symm
      · intro hp
        refine mem_image.mpr ⟨φ.symm p, ?_, φ.apply_symm_apply p⟩
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        have hr := (mem_filter.mp hp).2
        rcases Sym2.eq_iff.mp (hφ (φ.symm p)) with hs | hs
        · rw [← hs.1, ← hs.2]
          simpa using hr
        · rw [← hs.1, ← hs.2]
          simpa using hr.symm
    have h4 : ∀ a : I → Bool, PathSubtour.Nonconstant a →
        4 ≤ (univ.filter fun p : I × Bool => a p.1 ≠ a (R p).1).card := by
      intro a ha
      rw [← hcut a, card_image_iff.mpr (fun _ _ _ _ he => φ.injective he)]
      exact hfour a ha
    obtain ⟨k,hk,hs⟩ := h I R hR h4
    exact ⟨k,hk,(unordered_split_cover_iff g R φ hφ).mpr hs⟩
  · intro h I _ _ _ R hR h4
    let g : I × Bool → (I × Bool) × (I × Bool) := fun p => (p, R p)
    have hloop (p : I × Bool) : (g p).1.1 ≠ (g p).2.1 := hR p
    have hdegree (q : I × Bool) : (portEdges g q).card = 2 := by
      have heq : portEdges g q = side R q := by
        ext p
        simp only [portEdges, mem_filter, mem_univ, true_and, g, LineCore.mem_side]
      rw [heq]
      obtain ⟨i, b⟩ := q
      cases b
      · exact (LineCore.split hR i).1
      · exact (LineCore.split hR i).2.1
    have hfour : UnorderedFour g := by
      intro a ha
      simpa [g] using h4 a ha
    obtain ⟨k,hk,hu⟩ := h I (I × Bool) g hloop hdegree hfour
    let φ : (I × Bool) ≃ (I × Bool) := Equiv.refl _
    have hφ (p : I × Bool) : s(φ p, R (φ p)) = s((g p).1, (g p).2) := rfl
    exact ⟨k,hk,(unordered_split_cover_iff g R φ hφ).mp hu⟩

#print axioms unordered_split_cover_iff
#print axioms split_iff_unordered

open FractionalCuts TSPRealTours

/-- The bound has a test on all unordered port graphs, without a choice of cyclic order. -/
theorem half_integral_iff_unordered :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = (m : ℝ)) →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x) ↔
    (∀ (I E : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype E] [DecidableEq E]
      (g : E → (I × Bool) × (I × Bool)),
      (∀ e, (g e).1.1 ≠ (g e).2.1) →
      (∀ p : I × Bool, (portEdges g p).card = 2) →
      UnorderedFour g → ∃ k, 0 < k ∧ UnorderedSplitCover g k) :=
  half_integral_iff_split.trans (split_iff_unordered (fun k => 0 < k))

#print axioms half_integral_iff_unordered

end
end RailBridge.Subdivision
