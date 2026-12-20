import GateRing
import JoinRank

/-!
# The number of links that each color must use

Assign a label to each city. Each link is a pair of edges with the same projected ends.
For n labels, each connected color needs n − 1 or more links.
-/

namespace GateRing
open Finset RailBridge

variable {K W : Type} [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
    {T H : Finset E} {π : V → W} {L : K → E × E}

def covers (L : K → E × E) (π : V → W) : Prop :=
  ∀ e, π (edge e).1 ≠ π (edge e).2 →
    ∃ k, (e = (L k).1 ∨ e = (L k).2) ∧
    ((π (edge e).1 = π (edge (L k).1).1 ∧ π (edge e).2 = π (edge (L k).1).2) ∨
     (π (edge e).1 = π (edge (L k).1).2 ∧ π (edge e).2 = π (edge (L k).1).1))

def pay (H : Finset E) (a : E × E) : ℕ := min 1 (hit H a.1 + hit H a.2)

theorem link_rank (ht : Connected edge (T ∪ H)) (hπ : Function.Surjective π)
    (hl : covers L π) (hm : ∀ k, Mono T (L k)) :
    Fintype.card W - 1 ≤ ∑ k, if (L k).1 ∈ T then 1 else pay H (L k) := by
  let T' := univ.filter fun k => (L k).1 ∈ T ∨ 0 < pay H (L k)
  let g := fun k => (π (edge (L k).1).1,π (edge (L k).1).2)
  have hc : Connected g (∅ ∪ T') := by
    rw [empty_union]
    intro f hf a b
    obtain ⟨u,rfl⟩ := hπ a
    obtain ⟨v,rfl⟩ := hπ b
    refine ht (f ∘ π) ?_ u v
    intro e he
    simp only [Function.comp_apply]
    by_cases h : π (edge e).1 = π (edge e).2
    · exact congrArg f h
    obtain ⟨k,hk,horder⟩ := hl e h
    have hmem : k ∈ T' := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rcases mem_union.mp he with he | he
      · left
        rcases hk with rfl | rfl
        · exact he
        · exact (hm k).mpr he
      · right
        rcases hk with rfl | rfl <;> simp [pay,hit,he]
    have heq : f (π (edge (L k).1).1) = f (π (edge (L k).1).2) := hf k hmem
    rcases horder with h | h
    · rwa [h.1,h.2]
    · rw [h.1,h.2,heq]
  have hcard := connected_rank hc id (by simp)
  rw [image_id, card_univ] at hcard
  refine hcard.trans ?_
  unfold T'
  rw [card_filter]
  apply sum_le_sum
  intro k _
  by_cases hk : (L k).1 ∈ T
  · simp [hk]
  · simp only [hk,false_or,if_false]
    split <;> omega

theorem joint_rank (ht : Connected edge (T ∪ H)) (hb : Connected edge (Tᶜ ∪ H))
    (hπ : Function.Surjective π) (hl : covers L π) (hm : ∀ k, Mono T (L k)) :
    2 * (Fintype.card W - 1) ≤ Fintype.card K + ∑ k, pay H (L k) := by
  have hm' (k) : Mono Tᶜ (L k) := by simpa [Mono] using not_congr (hm k)
  rw [two_mul]
  refine (Nat.add_le_add (link_rank ht hπ hl hm) (link_rank hb hπ hl hm')).trans_eq ?_
  rw [← sum_add_distrib]
  calc
    _ = ∑ k, (1 + pay H (L k)) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases h : (L k).1 ∈ T <;> simp [h,add_comm]
    _ = _ := by simp [sum_add_distrib]

#print axioms link_rank
#print axioms joint_rank

/-!
## Three projections of the bipartite graph

The arms give a cycle with six links. With the gates, this cycle has nine links.
A doubled path with its two terminal pairs gives a cycle with seven links.
-/

def six (v : V) : I × Bool :=
  if v.2 = 2 ∨ v.2 = 3 then (v.1,true)
  else if v.2 = 6 ∨ v.2 = 7 then (v.1+1,true)
  else (v.1,false)

def nine (v : V) : I × Fin 3 :=
  (v.1, if v.2 = 2 ∨ v.2 = 3 then 1 else if v.2 = 6 ∨ v.2 = 7 then 2 else 0)

def seven (i : I) (s : Bool) (v : V) : Fin 7 :=
  if v.1 ≠ i then 0 else if s then
    ![0,1,0,0,0,6,0,0,0,0,0,0,2,3,4,5] v.2
  else ![1,0,0,0,6,0,0,0,2,3,4,5,0,0,0,0] v.2

def longLinks (u : I × Fin 3) : E × E :=
  ![arms u.1 false, arms u.1 true, gate u.1] u.2

theorem onto_six : Function.Surjective six := by
  unfold Function.Surjective
  decide

theorem onto_nine : Function.Surjective nine := by
  unfold Function.Surjective
  decide

theorem onto_seven : ∀ i s, Function.Surjective (seven i s) := by
  unfold Function.Surjective
  decide

theorem cover_six : covers (fun b : I × Bool => arms b.1 b.2) six := by
  unfold covers
  decide +kernel

theorem cover_nine : covers longLinks nine := by
  unfold covers
  decide +kernel

theorem cover_seven : ∀ i s, covers (path i s) (seven i s) := by
  unfold covers
  decide +kernel

#print axioms cover_six
#print axioms cover_nine
#print axioms cover_seven

end GateRing
