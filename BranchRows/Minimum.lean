import PriceSplice
import GirthPrice.Growth
import TerminalSearch.Expansion
import CycleMidpoint.Minority

/-!
# The repair cost of a monochromatic root
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

private theorem even_join_size (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A : Finset V} (ha : 2 ≤ A.card) {x : E → Bool} (hx : Parity g x)
    (h : Joins g (color x true) A) (h0 : Disjoint (color x true) (border g A)) :
    A.card ≤ (color x true ∩ inside g A).card := by
  have hmin (v : V) (hv : v ∈ A) : 2 ≤ (color x true ∩ star g v).card := by
    have hsub : {v} ⊂ A :=
      ⟨singleton_subset_iff.mpr hv,fun h => by have := card_le_card h; rw [card_singleton] at this; omega⟩
    obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp
      (joins_iff_cut.mp h _ (singleton_nonempty v) hsub)
    have heo : e ∈ star g v := by
      have := (mem_across.mp he').2.2
      simpa [star] using this
    have hp := card_pos.mpr (show (color x true ∩ star g v).Nonempty from
      ⟨e,mem_inter.mpr ⟨he,heo⟩⟩)
    have hv' : border g {v} = star g v := by ext; simp [border,star]
    obtain ⟨k,hk⟩ := even_inter_border (even_color hx hg true) {v}
    rw [hv'] at hk
    omega
  have hh := sum_le_sum hmin
  rw [sum_const,smul_eq_mul,shore_degrees hl,disjoint_iff_inter_eq_empty.mp h0,card_empty] at hh
  omega

/-- If the root sees only the first color, a repair must include an interior edge. -/
theorem monochrome_needs_repair (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hn : 3 ≤ Fintype.card V) {r : V} {x : E → Bool} {H : Finset E}
    (hx : Parity g x) (hr : ∀ e ∈ star g r, x e = false)
    (hc : ∀ c, Away g r (color x c ∪ H)) :
    (H ∩ inside g {r}ᶜ).Nonempty := by
  let A : Finset V := {r}ᶜ
  have ha : 2 ≤ A.card := by simp only [A,card_compl,card_singleton]; omega
  have heq : border g A = star g r := by ext; simp [A,border,star,not_iff_not]
  have hd : Disjoint (color x true) (border g A) := by
    rw [heq]
    exact disjoint_left.mpr fun e he hes => by simp [color,hr e hes] at he
  by_contra hno
  have hj (c : Bool) : Joins g (color x c) A := by
    intro u hu v hv f hf
    refine hc c f ?_ u v (by simpa [A] using hu) (by simpa [A] using hv)
    intro e he h₁ h₂
    have hi : e ∈ inside g A := by simp [A,h₁,h₂]
    rcases mem_union.mp he with he|he
    · exact hf _ (mem_inter.mpr ⟨he,hi⟩)
    exact (hno ⟨e,mem_inter.mpr ⟨he,hi⟩⟩).elim
  have ht := even_join_size hg hl ha hx (hj true) hd
  have hf := selected_connected_edges (card_pos.mp (by omega : 0 < A.card)) (hj false)
  have hp := paid_counts hg hl A
  rw [heq,hg.degree] at hp
  have hsum := card_union_add_card_inter (color x true ∩ inside g A)
    (color x false ∩ inside g A)
  have hboth : (color x true ∩ inside g A) ∩ (color x false ∩ inside g A) = ∅ := by
    ext e
    cases h : x e <;> simp [color,h]
  have hle := card_le_card (show color x true ∩ inside g A ∪ color x false ∩ inside g A ⊆
    inside g A from union_subset inter_subset_right inter_subset_right)
  rw [hboth,card_empty] at hsum
  omega

#print axioms monochrome_needs_repair

/-- A monochrome root needs one of the permitted edges.
The median test gives this state mass one third. -/
theorem permitted_allowance (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hn : 3 ≤ Fintype.card V) {r : V} {a : ℝ} (F : Finset E)
    (hp : ∃ P, StarPrice (star g r) P ∧ ∀ y : E → Bool,
      Even (∑ e ∈ star g r, (y e).toNat) →
      ∃ (x : E → Bool) (H : Finset E), Parity g x ∧ (∀ e ∈ star g r, x e = y e) ∧
        (∀ c, Away g r (color x c ∪ H)) ∧ H ∩ inside g {r}ᶜ ⊆ F ∧
        ((H ∩ F).card : ℝ) ≤ a * F.card + P y) :
    1 ≤ 3 * a * F.card := by
  obtain ⟨P,⟨e,he,hs,z,hz,hP⟩,hp⟩ := hp
  have hcost (s : Fin 4) :
      (if s = 0 then (1 : ℝ) else 0) ≤ a * F.card + z s := by
    let y := Function.extend e (pattern s) (fun _ => false)
    have heq : y ∘ e = pattern s := funext fun i => he.extend_apply (pattern s) (fun _ => false) i
    have hy : Even (∑ d ∈ star g r, (y d).toNat) := by
      rw [← hs,sum_image he.injOn]
      simpa only [← heq,Function.comp_apply] using pattern_even s
    obtain ⟨x,H,hx,hr,hc,hF,hw⟩ := hp y hy
    rw [hP,heq,pattern_state] at hw
    apply le_trans _ hw
    split
    · rename_i h
      have hzero (d : E) (hd : d ∈ star g r) : x d = false := by
        rw [hr d hd]
        rw [← hs] at hd
        obtain ⟨i,_,rfl⟩ := mem_image.mp hd
        exact (congrFun heq i).trans (by simp [pattern,h])
      have he := (monochrome_needs_repair hg hl hn hx hzero hc).mono
        (show H ∩ inside g {r}ᶜ ⊆ H ∩ F from fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,hF h⟩)
      exact_mod_cast card_pos.mpr he
    · exact Nat.cast_nonneg _
  have h0 := hcost 0
  have h1 := hcost 1
  have h2 := hcost 2
  simp at h0 h1 h2
  rcases hz.2 1 2 (by decide) (by decide) (by decide) with h|h <;> linarith

#print axioms permitted_allowance

/-- Unit interior prices and zero vertex prices force the allowance to be
one third divided by the number of interior edges or more. -/
theorem root_allowance_lower (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hn : 3 ≤ Fintype.card V) {r : V} {a : ℝ}
    (hp : ∃ P, StarPrice (star g r) P ∧ ∀ y : E → Bool,
      Even (∑ e ∈ star g r, (y e).toNat) →
      ∃ (x : E → Bool) (H : Finset E), Parity g x ∧ (∀ e ∈ star g r, x e = y e) ∧
        (∀ c, Away g r (color x c ∪ H)) ∧
        ((H ∩ inside g {r}ᶜ).card : ℝ) ≤ a * (inside g {r}ᶜ).card + P y) :
    1 ≤ 3 * a * (2 * (Fintype.card V : ℝ) - 4) := by
  have hc := paid_counts hg hl {r}ᶜ
  rw [show border g {r}ᶜ = star g r by ext; simp [border,star,not_iff_not],
    hg.degree,card_compl,card_singleton] at hc
  have hcast : ((inside g {r}ᶜ).card : ℝ) = 2 * (Fintype.card V : ℝ) - 4 := by
    have heq : (inside g {r}ᶜ).card + 4 = 2 * Fintype.card V := by omega
    have h' : ((inside g {r}ᶜ).card : ℝ) + 4 = 2 * (Fintype.card V : ℝ) := by exact_mod_cast heq
    linarith
  rw [← hcast]
  obtain ⟨P,hP,hp⟩ := hp
  apply permitted_allowance hg hl hn (r := r)
  refine ⟨P,hP,?_⟩
  intro y hy
  obtain ⟨x,H,hx,hr,hc,hw⟩ := hp y hy
  exact ⟨x,H,hx,hr,hc,inter_subset_right,hw⟩

#print axioms root_allowance_lower

end
end RailBridge.Paired
