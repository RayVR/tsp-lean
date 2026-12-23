import ManyPairs.Split
import ManyPairs.Count

/-!
# Costs of small cuts in the graph before identification
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical symmDiff
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V}

/-- The support of a cut, including each edge copy separately. -/
def cutSupport (g : E → V × V) (f : V → Bool) : Finset E :=
  univ.filter fun e => f (g e).1 ≠ f (g e).2

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem cutSupport_card (g : E → V × V) (f : V → Bool) :
    (cutSupport g f).card = boundary g f := by
  simp only [cutSupport, boundary, card_filter, ne_eq, jump, ite_not]

/-- Count a bridge twice. Count every other edge of a two-edge cut once. -/
def edgeLoss (g : E → V × V) (e : E) : ℕ :=
  if ∃ f, cutSupport g f = {e} then 2
  else if ∃ f, e ∈ cutSupport g f ∧ boundary g f = 2 then 1 else 0

/-- A pair can lose two units if it is a cut.
A cut that differs from the pair by one edge can cost one unit. -/
def pairLoss (g : E → V × V) (v : V) : ℕ :=
  if ∃ f, cutSupport g f ⊆ star g v ∧ boundary g f = 2 then 2
  else if ∃ f M, M ⊆ star g v ∧ M.card = 2 ∧ (cutSupport g f ∆ M).card = 1 then 1 else 0

def cutLoss (g : E → V × V) (I : Finset V) : ℕ :=
  (∑ e, edgeLoss g e) + ∑ i ∈ I, pairLoss g i

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem cut_lower (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (f : V → Bool) (hn : (cutSupport g f).Nonempty) :
    3 ≤ (cutSupport g f).card := by
  obtain ⟨e,he⟩ := hn
  rw [cutSupport_card]
  exact hc _ ⟨_,_,(mem_filter.mp he).2⟩

private theorem edgeLoss_zero (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (e : E) : edgeLoss g e = 0 := by
  unfold edgeLoss
  split
  · next h =>
    obtain ⟨f,hf⟩ := h
    have := cut_lower hc f (by rw [hf]; simp)
    rw [hf,card_singleton] at this
    omega
  split
  · next h =>
    obtain ⟨f,he,hf⟩ := h
    have := cut_lower hc f ⟨_,he⟩
    rw [cutSupport_card,hf] at this
    omega
  rfl

private theorem pairLoss_zero (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (h3 : ∀ f, boundary g f = 3 → ∀ v : V,
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) →
      2 ≤ ∑ e ∈ univ \ star g v, jump (f (g e).1) (f (g e).2))
    {v : V} (hv : (star g v).card = 4) :
    pairLoss g v = 0 := by
  unfold pairLoss
  split
  · next h =>
    obtain ⟨f,_,hf⟩ := h
    rw [← cutSupport_card] at hf
    have := cut_lower hc f (card_pos.mp (by omega))
    omega
  split
  · next h =>
    obtain ⟨f,M,hsub,hm,hf⟩ := h
    let C := cutSupport g f
    change (C ∆ M).card = 1 at hf
    have hne : C.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty] at hf
      have htmp : (∅ : Finset E) ∆ M = M := by ext a; simp [mem_symmDiff]
      rw [htmp,hm] at hf
      omega
    have hle : C \ M ⊆ C ∆ M := by
      intro e he
      exact mem_symmDiff.mpr (Or.inl (mem_sdiff.mp he))
    have hsmall := (card_le_card hle).trans hf.le
    have hC3 := cut_lower hc f hne
    change 3 ≤ C.card at hC3
    have hcard : C.card = 3 := by
      have := card_sdiff_add_card_inter C M
      have := card_le_card (inter_subset_right (s₁ := C) (s₂ := M))
      omega
    have haway : ∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y := by
      apply Classical.byContradiction
      intro h
      push_neg at h
      obtain ⟨e,he⟩ := hne
      have hs : star g v = C := star_of_constant_away hl v f ⟨_,_,(mem_filter.mp he).2⟩ h
      rw [hs,hcard] at hv
      omega
    have hsum := h3 f (by rw [←cutSupport_card]; exact hcard) v haway
    have heq : (∑ a ∈ univ \ star g v, jump (f (g a).1) (f (g a).2)) =
        (C \ star g v).card := by
      have hjump (a : E) : jump (f (g a).1) (f (g a).2) =
          if f (g a).1 ≠ f (g a).2 then 1 else 0 := by simp [jump]
      simp_rw [hjump]
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      apply congrArg card
      ext a
      simp only [C, cutSupport, mem_filter, mem_sdiff, mem_univ, true_and]
      exact and_comm
    rw [heq] at hsum
    have := card_le_card (sdiff_subset_sdiff (Subset.refl C) hsub)
    omega
  rfl

/-- The two cut tests give zero loss. -/
theorem cutLoss_zero (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (h3 : ∀ f, boundary g f = 3 → ∀ v : V,
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) →
      2 ≤ ∑ e ∈ univ \ star g v, jump (f (g e).1) (f (g e).2))
    (I : Finset V) (hd : ∀ i ∈ I, (star g i).card = 4) :
    cutLoss g I = 0 := by
  unfold cutLoss
  rw [sum_eq_zero (fun e _ => edgeLoss_zero hc e),
    sum_eq_zero (fun i hi => pairLoss_zero hl hc h3 (hd i hi)), zero_add]

#print axioms cutLoss_zero

end
end RailBridge.Paired
