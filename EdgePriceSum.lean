import PairingTours

/-!
# Remove specified edge copies by a price inequality

A price inequality for all nonnegative symmetric costs gives a comparison
of the multiplicities of each unordered pair. The residual multigraph works
for all symmetric costs, with either sign.
-/

namespace CircuitSwitch

open Finset

variable {V J : Type} {P Q : (V → V → ℝ) → ℝ}

/-- A finite list of edges without loops realizes the price. -/
def EdgeSum (P : (V → V → ℝ) → ℝ) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (e : E → V × V), (∀ i, (e i).1 ≠ (e i).2) ∧
    ∀ c, (∀ u v, c u v = c v u) → (∑ i, c (e i).1 (e i).2) = P c

theorem EdgeSum.zero : EdgeSum (fun _ : V → V → ℝ => 0) :=
  ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,fun _ _ => by simp⟩

theorem EdgeSum.edge {a b : V} (h : a ≠ b) : EdgeSum (fun c => c a b) :=
  ⟨Unit,inferInstance,fun _ => (a,b),fun _ => h,fun _ _ => by simp⟩

theorem EdgeSum.add (hp : EdgeSum P) (hq : EdgeSum Q) : EdgeSum (fun c => P c + Q c) := by
  obtain ⟨E,_,e,he,heq⟩ := hp
  obtain ⟨F,_,f,hf,hfq⟩ := hq
  refine ⟨E ⊕ F,inferInstance,Sum.elim e f,?_,fun c hs => ?_⟩
  · rintro (i | i)
    · exact he i
    · exact hf i
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,heq c hs,hfq c hs]

theorem EdgeSum.sum [Fintype J] {p : J → (V → V → ℝ) → ℝ} (hp : ∀ j, EdgeSum (p j)) :
    EdgeSum (fun c => ∑ j, p j c) := by
  classical
  choose E d e he heq using hp
  letI (j) : Fintype (E j) := d j
  refine ⟨Σ j, E j,inferInstance,fun i => e i.1 i.2,fun i => he i.1 i.2,fun c hs => ?_⟩
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun j _ => heq j c hs

private theorem EdgeSum.remove (hp : EdgeSum P) {a b : V}
    (h : ∀ c, (∀ u v, c u v = c v u) → (∀ u v, 0 ≤ c u v) → c a b ≤ P c) :
    EdgeSum (fun c => P c - c a b) := by
  classical
  obtain ⟨E,_,e,he,heq⟩ := hp
  let d := fun u v => if (u = a ∧ v = b) ∨ (v = a ∧ u = b) then (1 : ℝ) else 0
  have hd (u v) : d u v = d v u := if_congr or_comm rfl rfl
  obtain ⟨t,_,ht⟩ : ∃ t ∈ univ, d (e t).1 (e t).2 ≠ 0 := by
    apply exists_ne_zero_of_sum_ne_zero
    have hle := h d hd (fun _ _ => by unfold d; split <;> norm_num)
    rw [heq d hd]
    exact ne_of_gt ((show 0 < d a b by simp [d]).trans_le hle)
  have hone (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u) : c (e t).1 (e t).2 = c a b := by
    unfold d at ht
    split at ht
    next hit =>
      rcases hit with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂]
      exact hs _ _
    contradiction
  refine ⟨↥(univ.erase t),inferInstance,fun i => e i.val,fun i => he i.val,fun c hs => ?_⟩
  rw [sum_coe_sort (univ.erase t) (fun i => c (e i).1 (e i).2),
    sum_erase_eq_sub (mem_univ t),heq c hs,hone c hs]

/-- Subtract any sublist certified by the price test. -/
theorem EdgeSum.sub (hp : EdgeSum P) (hq : EdgeSum Q)
    (h : ∀ c, (∀ u v, c u v = c v u) → (∀ u v, 0 ≤ c u v) → Q c ≤ P c) :
    EdgeSum (fun c => P c - Q c) := by
  classical
  obtain ⟨E,_,e,_,heq⟩ := hq
  have aux (s : Finset E) (hs : ∀ c, (∀ u v, c u v = c v u) → (∀ u v, 0 ≤ c u v) →
      (∑ i ∈ s, c (e i).1 (e i).2) ≤ P c) :
      EdgeSum (fun c => P c - ∑ i ∈ s, c (e i).1 (e i).2) := by
    induction s using Finset.induction_on with
    | empty => simpa using hp
    | @insert i s hi ih =>
      have hle (c) hc hn := hs c hc hn
      simp only [sum_insert hi] at hle
      have ht := ih (fun c hc hn => (le_add_of_nonneg_left (hn (e i).1 (e i).2)).trans
        (hle c hc hn))
      have hu := ht.remove (a := (e i).1) (b := (e i).2) (fun c hc hn =>
        le_sub_iff_add_le.mpr (hle c hc hn))
      simpa only [sum_insert hi,sub_add_eq_sub_sub,sub_right_comm] using hu
  obtain ⟨F,d,f,hf,hfe⟩ := aux univ (fun c hc hn => by rw [heq c hc]; exact h c hc hn)
  exact ⟨F,d,f,hf,fun c hc => (hfe c hc).trans (congrArg (P c - ·) (heq c hc))⟩

end CircuitSwitch
