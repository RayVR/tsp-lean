import BridgeExchange
import Mathlib.Data.Fintype.Prod

/-!
# The anchor step inequality

Two edges from one vertex connect the other two vertices.
This file uses `fee_union`, `fee_attained`, and `fee_le` to show the inequality.
-/

namespace RailBridge

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem connected_univ : Connected (id : V × V → V × V) Finset.univ := by
  intro f hf i j
  exact hf (i, j) (mem_univ (i, j))

private theorem fee_pair_le_bridge (w : V × V → ℝ) (X : Finset (V × V)) (b x y : V) :
    fee id w (insert (b, x) (insert (b, y) X)) ≤ fee id w (insert (x, y) X) := by
  obtain ⟨F, hF, hfee⟩ := fee_attained (ends := (id : V × V → V × V)) (w := w)
    (X := insert (x, y) X) connected_univ
  have hconn : Connected (id : V × V → V × V) (insert (b, x) (insert (b, y) X) ∪ F) := by
    intro f hf i j
    have hbx : f b = f x :=
      hf (b, x) (mem_union_left _ (mem_insert_self _ _))
    have hby : f b = f y :=
      hf (b, y) (mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _)))
    apply hF f _ i j
    intro e he
    rcases mem_union.mp he with he | he
    · rcases mem_insert.mp he with rfl | he
      · exact hbx.symm.trans hby
      · exact hf e (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem he)))
    · exact hf e (mem_union_right _ he)
  have hle := fee_le (ends := (id : V × V → V × V)) (w := w) connected_univ hconn
  linarith

theorem anchor_step (w : V × V → ℝ) (X : Finset (V × V)) (b x y : V) :
    fee id w (insert (b,x) X) + fee id w (insert (b,y) X) ≤
    fee id w X + fee id w (insert (x,y) X) := by
  have hunion := fee_union (ends := (id : V × V → V × V)) (w := w) connected_univ
    X (insert (b, y) X) (insert (b, x) ∅) (subset_insert (b, y) X)
  rw [union_insert, union_empty, union_insert, union_empty] at hunion
  have hbridge := fee_pair_le_bridge w X b x y
  linarith

#print axioms RailBridge.anchor_step

end RailBridge

/-!
# The anchor average inequality

The sum for anchor edges is less than or equal to the sum for bridge edges.
This file uses induction on the edge set and `anchor_step` to show the inequality.
-/

namespace RailBridge

open Finset

private theorem sum_powerset_insert {E : Type} [DecidableEq E] {s : Finset E} {e : E}
    (he : e ∉ s) (f : Finset E → ℝ) :
    ∑ T ∈ (insert e s).powerset, f T =
      (∑ T ∈ s.powerset, f T) + ∑ T ∈ s.powerset, f (insert e T) := by
  rw [powerset_insert, sum_union]
  · congr 1
    refine sum_image fun T hT U hU hTU => ?_
    have heT : e ∉ T := fun h => he (mem_powerset.mp hT h)
    have heU : e ∉ U := fun h => he (mem_powerset.mp hU h)
    have herase := congrArg (fun S => S.erase e) hTU
    simpa [erase_insert heT, erase_insert heU] using herase
  · refine disjoint_left.mpr fun T hT hmem => ?_
    rcases mem_image.mp hmem with ⟨U, _, rfl⟩
    exact he (mem_powerset.mp hT (mem_insert_self e U))

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

theorem anchor_average (w : V × V → ℝ) (g : E → V × V) (a : E → V) (s : Finset E)
    (X : Finset (V × V)) :
    (∑ T ∈ s.powerset, fee id w
      (X ∪ s.image (fun e => (a e, if e ∈ T then (g e).1 else (g e).2)))) ≤
      ∑ T ∈ s.powerset, fee id w (X ∪ T.image g) := by
  induction s using Finset.induction_on generalizing X with
  | empty =>
    simp
  | @insert e s he ih =>
    rw [sum_powerset_insert he, sum_powerset_insert he]
    have h1 :
        ∑ T ∈ s.powerset, fee id w
            (X ∪ (insert e s).image (fun x => (a x, if x ∈ T then (g x).1 else (g x).2))) =
          ∑ T ∈ s.powerset, fee id w
            (insert (a e, (g e).2) X ∪
              s.image (fun x => (a x, if x ∈ T then (g x).1 else (g x).2))) := by
      refine sum_congr rfl fun T hT => ?_
      have heT : e ∉ T := fun h => he (mem_powerset.mp hT h)
      rw [image_insert, if_neg heT, union_insert, insert_union]
    have h2 :
        ∑ T ∈ s.powerset, fee id w
            (X ∪ (insert e s).image
              (fun x => (a x, if x ∈ insert e T then (g x).1 else (g x).2))) =
          ∑ T ∈ s.powerset, fee id w
            (insert (a e, (g e).1) X ∪
              s.image (fun x => (a x, if x ∈ T then (g x).1 else (g x).2))) := by
      refine sum_congr rfl fun T _ => ?_
      have himg :
          s.image (fun x => (a x, if x ∈ insert e T then (g x).1 else (g x).2)) =
            s.image (fun x => (a x, if x ∈ T then (g x).1 else (g x).2)) := by
        refine image_congr fun x hx => ?_
        have hxe : x ≠ e := fun h => he (h ▸ hx)
        simp [hxe]
      rw [image_insert, if_pos (mem_insert_self e T), himg, union_insert, insert_union]
    rw [h1, h2]
    have hih2 := ih (insert (a e, (g e).2) X)
    have hih1 := ih (insert (a e, (g e).1) X)
    have hsum :
        (∑ T ∈ s.powerset, fee id w (insert (a e, (g e).2) X ∪ T.image g)) +
          ∑ T ∈ s.powerset, fee id w (insert (a e, (g e).1) X ∪ T.image g) ≤
          (∑ T ∈ s.powerset, fee id w (X ∪ T.image g)) +
            ∑ T ∈ s.powerset, fee id w (X ∪ (insert e T).image g) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun T _ => ?_
      have hstep := anchor_step w (X ∪ T.image g) (a e) (g e).1 (g e).2
      rw [insert_union, insert_union, image_insert, union_insert]
      rw [Prod.mk.eta] at hstep
      linarith
    linarith

#print axioms RailBridge.anchor_average

end RailBridge
