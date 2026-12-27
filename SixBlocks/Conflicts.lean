import SixBlocks.Chips

/-!
# Color conflicts on the edges of a block

Adjacent cities prefer opposite colors. Each city at a link prefers the color of the link.
A conflict is an edge where one of these rules fails.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V} {x : E → Bool} {z : V → Bool} {e : E}

def conflicts (g : E → V × V) (S : Finset V) (x : E → Bool) (z : V → Bool) :=
  ((inside g S).filter fun e => z (g e).1 = z (g e).2) ∪
    ((border g S).filter fun e => x e ≠ z (pin g S e))

theorem conflicts_subset (hl : ∀ e, (g e).1 ≠ (g e).2) :
    conflicts g S x z ⊆ contacts g S := by
  intro e he
  rcases mem_union.mp he with h|h
  · exact mem_contacts.mpr ⟨hl e,Or.inl (mem_inside.mp (mem_filter.mp h).1).1⟩
  exact border_contacts _ _ (mem_filter.mp h).1

theorem internal_conflict (he : e ∈ inside g S) :
    e ∈ conflicts g S x z ↔ z (g e).1 = z (g e).2 := by
  have h : e ∉ border g S := fun hu =>
    mem_border.mp hu (iff_of_true (mem_inside.mp he).1 (mem_inside.mp he).2)
  simp only [conflicts,mem_union,mem_filter,he,h,true_and,false_and,or_false]

theorem link_conflict (he : e ∈ border g S) :
    e ∈ conflicts g S x z ↔ x e ≠ z (pin g S e) := by
  have h : e ∉ inside g S := fun hu =>
    mem_border.mp he (iff_of_true (mem_inside.mp hu).1 (mem_inside.mp hu).2)
  simp only [conflicts,mem_union,mem_filter,he,h,true_and,false_and,false_or]

theorem conflict_count (g : E → V × V) (S : Finset V) (x : E → Bool) (z : V → Bool) :
    ((conflicts g S x z).card : ℤ) =
      (∑ e ∈ inside g S, if z (g e).1 = z (g e).2 then (1 : ℤ) else 0) +
      ∑ e ∈ border g S, if x e ≠ z (pin g S e) then (1 : ℤ) else 0 := by
  have hd : Disjoint (inside g S) (border g S) :=
    disjoint_left.mpr fun e he hh =>
      mem_border.mp hh (iff_of_true (mem_inside.mp he).1 (mem_inside.mp he).2)
  rw [conflicts,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
    ← sum_filter,← sum_filter]
  simp

theorem odd_conflicts (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hb : (border g S).card = 6) (hx : Even (∑ e ∈ border g S, (x e).toNat)) (z : V → Bool) :
    (conflicts g S x z).card % 2 = 1 := by
  have hw := sum_incidence hl S (fun _ _ => (1 : ℤ))
  simp [hg.degree,hb] at hw
  have hsum : ((conflicts g S x z).card : ℤ) =
      (4 * (∑ v ∈ S, ((z v).toNat : ℤ)) - (inside g S).card -
        ∑ e ∈ border g S, ((x e).toNat : ℤ)) +
      2 * ((∑ e ∈ inside g S, if !z (g e).1 && !z (g e).2 then (1 : ℤ) else 0) +
        ∑ e ∈ border g S, if x e && !z (pin g S e) then (1 : ℤ) else 0) := by
    have hz := sum_incidence hl S (fun v _ => ((z v).toNat : ℤ))
    simp only [sum_const,nsmul_eq_mul,hg.degree,Nat.cast_ofNat,← mul_sum] at hz
    have hi :
        (∑ e ∈ inside g S, if z (g e).1 = z (g e).2 then (1 : ℤ) else 0) =
        (∑ e ∈ inside g S, (((z (g e).1).toNat : ℤ) + (z (g e).2).toNat)) -
          (inside g S).card + 2 * ∑ e ∈ inside g S, if !z (g e).1 && !z (g e).2 then (1 : ℤ) else 0 := by
      rw [show ((inside g S).card : ℤ) = ∑ _e ∈ inside g S, (1 : ℤ) by simp,
        mul_sum,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl fun e _ => by cases z (g e).1 <;> cases z (g e).2 <;> norm_num
    have ho :
        (∑ e ∈ border g S, if x e ≠ z (pin g S e) then (1 : ℤ) else 0) =
        (∑ e ∈ border g S, ((z (pin g S e)).toNat : ℤ)) -
        (∑ e ∈ border g S, ((x e).toNat : ℤ)) +
          2 * ∑ e ∈ border g S, if x e && !z (pin g S e) then (1 : ℤ) else 0 := by
      rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl fun e _ => by cases x e <;> cases z (pin g S e) <;> norm_num
    rw [conflict_count,hi,ho,hz]
    ring
  obtain ⟨n,hn⟩ := hx
  rw [← Nat.cast_sum,← Nat.cast_sum,hn] at hsum
  omega

#print axioms odd_conflicts

end
end RailBridge.SixBlock
