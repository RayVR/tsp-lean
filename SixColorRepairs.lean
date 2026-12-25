import RepairTriangle
import RepairLaw

/-!
# Six colors and a specified tree

Use three binary columns and their complements.
The third column is the sum of the first two.
One tree and two copies of a common connection for the first column
suffice for all six repairs. The tree can change between repetitions.
-/

namespace RailBridge.Paired

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}
    {K T : Finset E} {x : E → Bool}

private theorem two_ranks (ha : Connected g univ)
    (hx : ∀ b, Connected g (color x b ∪ K)) (P : Finset E) :
    ∑ b, repairRank g (color x b) P ≤ (K ∩ P).card := by
  have hf (b) : Connected g (color x b ∪ K.filter fun e => x e ≠ b) := by
    refine connected_mono (hx b) ?_
    intro e he
    by_cases hb : x e = b
    · exact mem_union_left _ (by simp [color,hb])
    exact mem_union_right _ (mem_filter.mpr
      ⟨(mem_union.mp he).resolve_left (by simp [color,hb]),hb⟩)
  apply (sum_le_sum fun b _ => repair_rank_le ha (hf b) P).trans
  rw [Fintype.sum_bool,filter_inter,filter_inter,card_filter,card_filter,← sum_add_distrib]
  exact le_of_eq <| calc
    _ = ∑ _e ∈ K ∩ P, 1 := sum_congr rfl fun e _ => by cases he : x e <;> simp
    _ = _ := by simp

/-- Any one tree supplies all four repairs of the last two columns
if the two colors of the first column connect without extra edges. -/
theorem six_color_repairs (ha : Connected g univ)
    (hx : ∀ b, Connected g (color x b ∪ K)) (ht : Connected g T) (y : E → Bool) :
    ∃ F : Fin 3 × Bool → Finset E,
      (∀ i, Connected g (color (![x,y,fun e => x e ^^ y e] i.1) i.2 ∪ F i)) ∧
      ∀ e, copies F e ≤ (if e ∈ T then 1 else 0) + 2 * (if e ∈ K then 1 else 0) := by
  let z (e) := x e ^^ y e
  apply repair_pack (g := fun _ => g)
    (S := fun i : Fin 3 × Bool => color (![x,y,z] i.1) i.2)
    (b := fun e => (if e ∈ T then 1 else 0) + 2 * (if e ∈ K then 1 else 0)) (fun _ => ha)
  intro P
  have h := repair_triangle ha (fun _ => le_of_lt zero_lt_one) Pᶜ y z
  have he : (fun e => y e ^^ z e) = x := by
    funext e
    unfold z
    cases x e <;> cases y e <;> rfl
  rw [he] at h
  let r (a : E → Bool) := ∑ b, repairRank g (color a b) P
  have hle : r y + r z ≤ repairRank g ∅ P + r x := by
    have hh : (r y : ℝ) + (r z : ℝ) ≤ (repairRank g ∅ P : ℝ) + (r x : ℝ) := by
      simpa only [r,Nat.cast_sum,repairRank_eq_fee ha,empty_union] using h
    exact_mod_cast hh
  have hr : r x ≤ (K ∩ P).card := two_ranks ha hx P
  have hs : repairRank g ∅ P ≤ (T ∩ P).card := repair_rank_le ha (by simpa using ht) P
  rw [Fintype.sum_prod_type,Fin.sum_univ_three,sum_add_distrib,← mul_sum,
    ← card_filter,← card_filter,filter_mem_eq_inter,filter_mem_eq_inter,inter_comm P T,inter_comm P K]
  change r x + r y + r z ≤ _
  omega

#print axioms six_color_repairs

end
end RailBridge.Paired
