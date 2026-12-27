import RepairLaw
import EvenComponents

/-!
# Savings on a common partition

The labels for the different colors give one common partition.
Two parts joined by a prescribed edge must agree in its coordinate.
This saves one unit of the count at each of the two parts.
-/

namespace RailBridge.Precolor
open Finset Uniform
noncomputable section

variable {L Y : Type} [DecidableEq Y]

/-- A marked member of a fiber has a second member.
A fiber of size t can therefore have at most 2(t−1) marks. -/
theorem fiber_count (S : Finset L) (p : L → Y) (d : L → Prop) [DecidablePred d]
    (h : ∀ x ∈ S, d x → ∃ y ∈ S, x ≠ y ∧ p x = p y) :
    (∑ x ∈ S, if d x then 1 else 0) + 2 * (S.image p).card ≤ 2 * S.card := by
  classical
  let T (i) := S.filter fun x => p x = i
  have hh (i) (hi : i ∈ S.image p) :
      (∑ x ∈ T i, if d x then 1 else 0) + 2 ≤ 2 * (T i).card := by
    rw [← card_filter]
    rcases (T i |>.filter d).eq_empty_or_nonempty with he|⟨x,hx⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      have := card_pos.mpr (show (T (p x)).Nonempty from
        ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
      rw [he,card_empty]
      omega
    obtain ⟨ht,hd⟩ := mem_filter.mp hx
    obtain ⟨hs,hp⟩ := mem_filter.mp ht
    obtain ⟨y,hy,hxy,he⟩ := h _ hs hd
    have ht' : y ∈ T i := mem_filter.mpr ⟨hy,he.symm.trans hp⟩
    have h₂ : 1 < (T i).card := one_lt_card.mpr ⟨x,ht,y,ht',hxy⟩
    exact (Nat.add_le_add_right (card_filter_le _ _) _).trans (by omega)
  have ht : ∀ x ∈ S, p x ∈ S.image p := fun _ hx => mem_image_of_mem _ hx
  have hu := sum_le_sum hh
  unfold T at hu
  rw [sum_add_distrib,sum_fiberwise_of_maps_to ht,sum_const,smul_eq_mul,← mul_sum,
    ← card_eq_sum_card_fiberwise ht] at hu
  rwa [Nat.mul_comm (S.image p).card] at hu

#print axioms fiber_count

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : E → V × V} {M : Finset E} {c : E → I}

def seen (g : E → V × V) (M : Finset E) (c : E → I) (S : Finset V) : Finset I :=
  ((border g S) ∩ M).image c

theorem coordinate (f : V → I → V) (i : I)
    (hf : ∀ e ∈ M, f (g e).1 (c e) = f (g e).2 (c e)) :
    (∑ x ∈ univ.image f, if i ∈ seen g M c (univ.filter fun v => f v = x) then 1 else 0) +
      2 * (univ.image (fun v => f v i)).card ≤ 2 * (univ.image f).card := by
  have hs : (univ.image f).image (fun x => x i) = univ.image (fun v => f v i) :=
    image_image
  rw [← hs]
  apply fiber_count
  intro x _ hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  obtain ⟨hb,hm⟩ := mem_inter.mp he
  simp only [mem_border,mem_filter,mem_univ,true_and] at hb
  have hh := hf _ hm
  by_cases h : f (g e).1 = x
  · subst x
    exact ⟨_,mem_image_of_mem _ (mem_univ (g e).2),fun hh' =>
      hb (iff_of_true rfl hh'.symm),hh⟩
  have hw : f (g e).2 = x := by tauto
  subst x
  exact ⟨_,mem_image_of_mem _ (mem_univ (g e).1),Ne.symm h,hh.symm⟩

theorem seen_sum (f : V → I → V)
    (hf : ∀ e ∈ M, f (g e).1 (c e) = f (g e).2 (c e)) :
    (∑ x ∈ univ.image f, (seen g M c (univ.filter fun v => f v = x)).card) +
      2 * (∑ i, (univ.image (fun v => f v i)).card) ≤
      2 * Fintype.card I * (univ.image f).card := by
  have hh := sum_le_sum (s := univ) fun i _ => coordinate (c := c) f i hf
  rw [sum_add_distrib,sum_comm,← mul_sum,sum_const,card_univ,smul_eq_mul,
    ← mul_assoc,Nat.mul_comm (Fintype.card I) 2] at hh
  simpa only [← card_filter,filter_mem_eq_inter,univ_inter] using hh

#print axioms coordinate
#print axioms seen_sum

end
end RailBridge.Precolor
