import LinkPaths.Fibers

/-!
# The bound from the widths of the parts

The common partition has one coordinate per color.
A marked color across a part reduces the required count of
additional edges by half a unit at that part.
-/

namespace RailBridge.Precolor
open Finset Uniform
noncomputable section

variable {V E I L : Type} [Fintype V] [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E] [DecidableEq I] [DecidableEq L]
    {g : E → V × V} {M : Finset E} {c : E → I}

/-- Count a prescribed color once, irrespective of its multiplicity. -/
def width (g : E → V × V) (M : Finset E) (c : E → I) (S : Finset V) : ℕ :=
  (border g S \ M).card + (seen g M c S).card

/-- Only unmarked edges from P can cross between different labels.
Each such edge meets two parts. -/
theorem free_sum (P : Finset E) (f : V → L)
    (hf : ∀ e, e ∉ P → f (g e).1 = f (g e).2) :
    ∑ x ∈ univ.image f, (border g (univ.filter fun v => f v = x) \ M).card ≤
      2 * (P \ M).card := by
  let d (x : L) (e : E) := ¬ (f (g e).1 = x ↔ f (g e).2 = x)
  have h (x) : border g (univ.filter fun v => f v = x) \ M ⊆ (P \ M).filter (d x) := by
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    simp only [mem_border,mem_filter,mem_univ,true_and] at h₁
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨by
      by_contra hn
      exact h₁ (by rw [hf e hn]),h₂⟩,h₁⟩
  refine (sum_le_sum (fun x _ => card_le_card (h x))).trans ?_
  simp_rw [card_filter]
  rw [sum_comm]
  have h₂ (e) : (∑ x ∈ univ.image f, if d x e then 1 else 0 : ℕ) ≤ 2 := by
    rw [← card_filter]
    have hs : ((univ.image f).filter fun x => d x e) ⊆ {f (g e).1,f (g e).2} := by
      intro x hx
      simp only [d,mem_filter] at hx
      simp only [mem_insert,mem_singleton]
      by_contra! hn
      exact hx.2 (iff_of_false hn.1.symm hn.2.symm)
    exact (card_le_card hs).trans card_le_two
  exact (sum_le_sum fun e _ => h₂ e).trans (by simp [Nat.mul_comm])

#print axioms free_sum

theorem part_sum (q : V → ℕ)
    (hw : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      2 * Fintype.card I ≤ width g M c S + ∑ v ∈ S, q v)
    (f : V → L) (hn : 1 < (univ.image f).card) :
    2 * Fintype.card I * (univ.image f).card ≤
      (∑ x ∈ univ.image f, (border g (univ.filter fun v => f v = x) \ M).card) +
      (∑ x ∈ univ.image f, (seen g M c (univ.filter fun v => f v = x)).card) + ∑ v, q v := by
  have hm : ∀ v ∈ (univ : Finset V), f v ∈ univ.image f :=
    fun _ hv => mem_image_of_mem _ hv
  rw [← sum_fiberwise_of_maps_to hm q,← sum_add_distrib,← sum_add_distrib]
  have h (x) (hx : x ∈ univ.image f) :
      2 * Fintype.card I ≤ width g M c (univ.filter fun v => f v = x) +
        ∑ v ∈ (univ.filter fun v => f v = x), q v := by
    obtain ⟨u,hu,he⟩ := mem_image.mp hx
    obtain ⟨y,hy,hy'⟩ := exists_ne_of_one_lt_card hn x
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    apply hw _ ⟨u,mem_filter.mpr ⟨hu,he⟩⟩
    intro ht
    exact hy' (mem_filter.mp (ht.symm ▸ hv :
      v ∈ (univ.filter fun v => f v = x))).2
  exact le_trans (by rw [sum_const,smul_eq_mul,Nat.mul_comm] : _ ≤
    ∑ _ ∈ univ.image f, 2 * Fintype.card I) (sum_le_sum h)

theorem demand [Nonempty V]
    (q : V → ℕ) (hq : ∑ v, q v ≤ 2 * Fintype.card I)
    (hw : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      2 * Fintype.card I ≤ width g M c S + ∑ v ∈ S, q v)
    (P : Finset E) (f : V → I → V)
    (hf : ∀ e ∈ M, f (g e).1 (c e) = f (g e).2 (c e))
    (hp : ∀ e, e ∉ P → f (g e).1 = f (g e).2) :
    ∑ i, ((univ.image (fun v => f v i)).card - 1) ≤ (P \ M).card := by
  have hn (i) : 0 < (univ.image (fun v => f v i)).card :=
    card_pos.mpr (univ_nonempty.image _)
  by_cases h : 1 < (univ.image f).card
  · have h₁ := part_sum q hw f h
    have h₂ := free_sum (M := M) P f hp
    have h₃ := seen_sum (c := c) f hf
    have h₄ : (∑ i, ((univ.image (fun v => f v i)).card - 1)) + Fintype.card I =
        ∑ i, (univ.image (fun v => f v i)).card := by
      conv_lhs => rhs; rw [show Fintype.card I = ∑ _ : I, (1 : ℕ) by simp]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hn i)
    omega
  refine le_trans (le_of_eq (sum_eq_zero fun i _ => ?_)) (Nat.zero_le _)
  have he : (univ.image (fun v => f v i)).card ≤ 1 := by
    rw [show (fun v => f v i) = (fun y => y i) ∘ f from rfl,← image_image]
    exact card_image_le.trans (not_lt.mp h)
  omega

#print axioms part_sum
#print axioms demand

end
end RailBridge.Precolor
