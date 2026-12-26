import PathPins
import PathSampleRank

/-!
# Prescribe the turns on two paths

The sum of the child turns must equal the turn at the root.
This is the only linear constraint. Each color spans, so the
two boundary equations have solutions independently.
-/

namespace CutParityLaw.PathPair

open Finset RailBridge Bundle
noncomputable section
local notation "𝔽" => ZMod 2

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

omit [Fintype I] in
theorem hit_union (g : B → I × I) {S T : Finset B} (h : Disjoint S T) (i : I) :
    hit g (S ∪ T) i = hit g S i + hit g T i := by
  unfold hit
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases hS : b ∈ S
  · simp [hS, disjoint_left.mp h hS]
  simp [hS]

/-- The mixed row has a prescribed turn in each child. -/
theorem mix (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (f : Fin 4 → Bool) (hf : (∑ j, bit (f j)) = 0)
    (z : I → 𝔽) (hz : ∑ i, z i = turn A.root f) :
    ∃ (F : Finset B) (c : I → Fin 4 → Bool),
      (∀ i, (∑ j, bit (c i j)) = 0) ∧ (∀ i, turn (A.child i) (c i) = z i) ∧
      (∀ j, c (u j).1 (u j).2 = f j) ∧
      ∀ b, c (e b).1.1 (e b).1.2 = decide (b ∈ F) ∧
        c (e b).2.1 (e b).2.2 = decide (b ∈ F) := by
  let p (j) := parity A.root j && f j
  let q (i) := z i + outside u p i
  have hq : ∑ i, q i = 0 := by
    have hp : ∑ j, bit (p j) = turn A.root f := by
      apply sum_congr rfl
      intro j _
      unfold p
      cases parity A.root j <;> simp [bit]
    simp only [q,sum_add_distrib,outside_sum,hp,hz,CharTwo.add_self_eq_zero]
  have hq' : ∑ i, (q i + outside u f i) = 0 := by
    rw [sum_add_distrib,hq,outside_sum,hf,add_zero]
  obtain ⟨S,hS,hs⟩ := hit_boundary A.connected (u 0).1 q hq
  obtain ⟨T,hT,ht⟩ := hit_boundary A.other (u 0).1 _ hq'
  obtain ⟨c,hc,he⟩ := assign hu f (S ∪ T)
  refine ⟨_,c,?_,?_,hc,he⟩
  · intro i
    have hd : Disjoint S T := disjoint_compl_right.mono hS hT
    rw [pin_sum hu f _ c hc he,hit_union _ hd,hs,ht,← add_assoc (q i),
      CharTwo.add_self_eq_zero,zero_add,CharTwo.add_self_eq_zero]
  intro i
  have h : A.edges ∩ (S ∪ T) = S := by
    rw [inter_union_distrib_left,inter_eq_right.mpr hS,
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_right hT),union_empty]
  rw [A.turn_sum hu f _ c hc he,h,hs]
  change outside u p i + (z i + outside u p i) = z i
  rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]

/-- One decomposition suffices for a compatible choice of turns. -/
theorem rule_of_turns (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (hr : RegularShore (lower e) (Prod.fst ∘ u))
    (f : Fin 4 → Bool) (hf : (∑ j, bit (f j)) = 0) (ha : turn A.root f ≠ 1 → A.root.1 ≠ 2)
    (z : I → 𝔽) (hz : ∑ i, z i = turn A.root f)
    (hd : ∀ i, z i ≠ 1 → (A.child i).1 ≠ 2) :
    HasRule u e (output A.root (turn A.root f)) := by
  haveI : Nonempty I := ⟨(u 0).1⟩
  obtain ⟨F,c,he,ht,hp,hb⟩ := A.mix hu f hf z hz
  obtain ⟨r,hR,hr'⟩ := six_patterns A.root A.pair f hf ha
  choose w hw hw' using fun i => six_patterns (A.child i) (A.pairs i) (c i) (he i)
    (by rw [ht]; exact hd i)
  refine hasRule_of_samples hu hr (r := r) (t := fun x i => w i x)
    (c := fun i => output (A.child i) (turn (A.child i) (c i)))
    (fun _ => by norm_num) (by norm_num [Fintype.sum_prod_type,Fintype.sum_bool])
    hR hw (A.half F) (A.mixed_partition F) ?_
  intro x
  constructor
  · intro j
    rw [hw',hr',hp,A.pins]
  intro b
  have h {s : Bool} (hs : s = true ↔ b ∈ A.edges) : s = decide (b ∈ A.edges) :=
    Bool.eq_iff_iff.mpr (by simpa using hs)
  rw [hw',hw',(hb b).1,(hb b).2,h (A.ends b).1,h (A.ends b).2]
  simp [sample]

#print axioms mix
#print axioms rule_of_turns

end
end CutParityLaw.PathPair
