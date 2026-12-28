import FactorSwaps.Sides

/-!
# Minimum internal degree of a small cut

Use a shore of least size among the subsets with at least L
vertices and fewer than 2L(d-1) exits. A set of L vertices has
at most L internal edges by girth. Deletion of one vertex
therefore gives a minimum internal degree of d+1.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A U : Finset V} {d L r K : ℕ}

open scoped Classical

omit [DecidableEq E] in
theorem volume (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (U : Finset V) :
    2*d * U.card = 2 * (inside g U).card + (border g U).card := by
  let q (v : V) := if v ∈ U then 1 else 0
  have hq : (∑ v, q v) = U.card := by simp [q]
  rw [← hq,← hd,inside,border,card_filter,card_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : (g e).1 ∈ U <;> by_cases h' : (g e).2 ∈ U <;> simp [q,h,h']

omit [Fintype V] in
private theorem remove_vertex (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V) :
    (inside g (A.erase v)).card + (inside g A ∩ border g {v}).card = (inside g A).card := by
  have he : inside g (A.erase v) = inside g A \ border g {v} := by
    ext e
    simp only [mem_inside,mem_erase,mem_sdiff,mem_border,mem_singleton]
    have hn : (g e).1 = v → (g e).2 ≠ v := fun h h' => hl e (h.trans h'.symm)
    tauto
  rw [he,card_sdiff_add_card_inter]

omit [Fintype V] in
theorem internal_sum (hl : ∀ e, (g e).1 ≠ (g e).2) (hu : U ⊆ A) :
    (∑ v ∈ U, (inside g A ∩ border g {v}).card) =
      2 * (inside g U).card + (inside g A ∩ border g U).card := by
  have hu' : inside g U ⊆ inside g A :=
    fun _ he => mem_inside.mpr ⟨hu (mem_inside.mp he).1,hu (mem_inside.mp he).2⟩
  rw [← inter_eq_right.mpr hu', ← filter_mem_eq_inter, ← filter_mem_eq_inter,
    card_filter,card_filter,mul_sum,← sum_add_distrib]
  simp_rw [← filter_mem_eq_inter,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have hs (v : V) :
      (if e ∈ border g {v} then 1 else 0 : ℕ) =
      (if (g e).1 = v then 1 else 0) + (if (g e).2 = v then 1 else 0) := by
    by_cases h : (g e).1 = v
    · have hn : (g e).2 ≠ v := fun h' => hl e (h.trans h'.symm)
      simp [h,hn]
    simp [h]
  simp_rw [hs]
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]
  by_cases h : (g e).1 ∈ U <;> by_cases h' : (g e).2 ∈ U <;> simp [h,h']

omit [Fintype V] in
theorem exact_length (hl : ∀ e, (g e).1 ≠ (g e).2) (hg : Girth g L)
    (hL : 3 ≤ L) (ha : A.card = L) : (inside g A).card ≤ L := by
  by_contra! hm
  have h (v) (hv : v ∈ A) : (inside g A).card + 2 ≤
      L + (inside g A ∩ border g {v}).card := by
    have hs := card_erase_of_mem hv
    have hw := hg (A.erase v) (card_pos.mp (by omega)) (by omega)
    have := remove_vertex (A := A) hl v
    omega
  have he := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,internal_sum hl (Subset.rfl : A ⊆ A)] at he
  have hz : inside g A ∩ border g A = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_inter.mp he).1
    exact mem_border.mp (mem_inter.mp he).2 (iff_of_true h₁ h₂)
  simp only [hz,card_empty,sum_const,smul_eq_mul,ha] at he
  have hpos : (2:ℤ) < L := by omega
  have hpos' : (L:ℤ) < (inside g A).card := by omega
  zify at he
  nlinarith only [he,mul_pos (sub_pos.mpr hpos) (sub_pos.mpr hpos')]

#print axioms exact_length

theorem minimum_shore (hl : ∀ e, (g e).1 ≠ (g e).2) (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hg : Girth g L) (hL : 3 ≤ L) (hd' : 2 ≤ d)
    (ha : L ≤ A.card) (hb : (border g A).card < 2 * L * (d - 1))
    (hm : ∀ B ⊆ A, L ≤ B.card → (border g B).card < 2 * L * (d - 1) → A.card ≤ B.card) :
    ∀ v ∈ A, d+1 ≤ (inside g A ∩ border g {v}).card := by
  have ht : L < A.card := by
    by_contra! h
    have he := exact_length hl hg hL (le_antisymm h ha)
    have hv := volume hd A
    rw [le_antisymm h ha] at hv
    have hh : 2 * L * (d - 1) + 2 * L = 2 * d * L := by
      rw [← Nat.mul_succ,show (d-1).succ = d by omega]
      ring
    omega
  intro v hv
  have hs := card_erase_of_mem hv
  have he : 2 * L * (d - 1) ≤ (border g (A.erase v)).card := by
    by_contra hn
    have hh := hm (A.erase v) (erase_subset v A) (by omega) (lt_of_not_ge hn)
    omega
  have ht := remove_vertex (A := A) hl v
  have hw := volume hd (A.erase v)
  have hw' := volume hd A
  rw [show A.card = (A.erase v).card + 1 by omega,mul_add,mul_one] at hw'
  omega

/-- Below this order a shore with L or more cities must have
at least 2L(d-1) exits. -/
theorem shore_width (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hg : Girth g L) (hL : 3 ≤ L) (hd' : 2 ≤ d)
    (hr : 2 * r < L) (ha : L ≤ A.card)
    (hs : A.card < d ^ r + 2 * (∑ j ∈ range r, d ^ j)) :
    2 * L * (d - 1) ≤ (border g A).card := by
  by_contra! hb
  let S := A.powerset.filter fun U => L ≤ U.card ∧ (border g U).card < 2 * L * (d - 1)
  have hs' : A ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ha,hb⟩
  obtain ⟨U,hu,hm⟩ := exists_min_image S Finset.card ⟨_,hs'⟩
  obtain ⟨hh,ha',hb'⟩ := mem_filter.mp hu
  have hv := minimum_shore hl hd hg hL hd' ha' hb' fun B hB h₁ h₂ =>
    hm _ (mem_filter.mpr ⟨mem_powerset.mpr (hB.trans (mem_powerset.mp hh)),h₁,h₂⟩)
  apply (not_le_of_gt hs)
  refine le_trans ?_ (card_le_card (mem_powerset.mp hh))
  refine internal_growth hl (fun W _ h h' => hg _ (card_pos.mp (by omega)) h')
    (card_pos.mp (by omega)) hr ?_
  intro W hW
  have ht := sum_le_sum (s := W) fun v hv' => hv v (hW hv')
  rwa [internal_sum hl hW,sum_const,smul_eq_mul,mul_comm W.card] at ht

#print axioms minimum_shore
#print axioms shore_width

end
end RailBridge.GirthTours
