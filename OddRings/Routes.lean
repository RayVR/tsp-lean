import OddRings.BlockPaths
import OddRings.RoadCuts

/-!
# Three paths through the chain

The permutation at the back of one block cancels at the next block.
Each path thus returns to its original index at the last port.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Paired PairRank

def lane (m : Fin 3) (k : ℕ) : Equiv.Perm (Fin 3) :=
  if k % 2 = 0 then Equiv.refl _ else mate m

def gate (m : Fin 3) (k : ℕ) (j : Fin 3) := portAt k (lane m k j)

def track (m : Fin 3) : Route → Bool
  | .inl (_,e) => short m e
  | .inr (t,j) => mark m ((lane m (t.val+1)).symm j)

def charge (m : Fin 3) (b : Bool) (f : Town → ℕ) (i : Fin 8) (k : ℕ) :=
  ∑ j ∈ color (mark m) b, f (i,gate m k j)

theorem local_degree (m : Fin 3) (b : Bool) (f : Town → ℕ) (i : Fin 8) :
    (∑ e ∈ color (short m) b, (f (i,(pole e).1) + f (i,(pole e).2))) +
      (charge m b f i i.val + charge m b f i (i.val+1)) =
        2 * ∑ v, f (i,v) := by
  have h := block_degree m b (fun v => f (i,v))
  rw [sum_add_distrib (s := color (mark m) b)] at h
  unfold charge gate portAt lane
  by_cases hi : i.val % 2 = 0
  · simpa only [hi,show (i.val+1)%2 ≠ 0 by omega,↓reduceIte,Equiv.refl_apply] using h
  simp only [hi,show (i.val+1)%2 = 0 by omega,↓reduceIte,Equiv.refl_apply]
  rwa [add_comm (∑ j ∈ color (mark m) b, f (i,back (mate m j)))]

private theorem link_charge (m : Fin 3) (b : Bool) (f : Town → ℕ) (t : Fin 7) :
    (∑ j, if track m (.inr (t,j)) = b then
      f (road (.inr (t,j))).1 + f (road (.inr (t,j))).2 else 0) =
      charge m b f t.castSucc (t.val+1) + charge m b f t.succ (t.val+1) := by
  rw [← Equiv.sum_comp (lane m (t.val+1))]
  rw [charge,charge,← sum_add_distrib]
  simp [track,road,gate,color,sum_filter]

theorem row_degree (m : Fin 3) (b : Bool) (f : Town → ℕ) :
    (∑ e ∈ color (track m) b, (f (road e).1 + f (road e).2)) +
      (∑ i ∈ color (mark m) b, (f (pins i).1 + f (pins i).2)) = 2 * ∑ w, f w := by
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ => local_degree m b f i
  have h₀ : (∑ i ∈ color (mark m) b, (f (pins i).1 + f (pins i).2)) =
      charge m b f 0 0 + charge m b f (Fin.last 7) (7+1) := by
    rw [sum_add_distrib]
    rfl
  simp only [sum_add_distrib (s := (univ : Finset (Fin 8))),← mul_sum] at h
  rw [Fin.sum_univ_succ (fun i : Fin 8 => charge m b f i i.val),
    Fin.sum_univ_castSucc (fun i : Fin 8 => charge m b f i (i.val+1))] at h
  rw [h₀,color,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [link_charge,sum_add_distrib (s := (univ : Finset (Fin 7)))]
  simp only [track,road]
  simp only [color,sum_filter,Fin.coe_castSucc,Fin.val_succ,Fin.val_zero,Fin.val_last] at h
  omega

#print axioms row_degree

theorem row_paths {Y : Type} (m : Fin 3) (b : Bool) (f : Town → Y)
    (he : ∀ e ∈ color (track m) b, f (road e).1 = f (road e).2) :
    (∀ i ∈ color (mark m) b, f (pins i).1 = f (pins i).2) ∧
      (∀ w, ∃ i ∈ color (mark m) b, f w = f (pins i).1) := by
  have h (i : Fin 8) := block_labels m b (fun w => f (i,w))
    (fun e h => he (.inl (i,e)) (by simpa [color,track] using h))
  have local_eq (i : Fin 8) (j) (hj : j ∈ color (mark m) b) :
      f (i,gate m i.val j) = f (i,gate m (i.val+1) j) := by
    unfold gate portAt lane
    by_cases hi : i.val % 2 = 0
    · simpa only [hi,show (i.val+1)%2 ≠ 0 by omega,↓reduceIte,Equiv.refl_apply]
        using (h i).1 j hj
    simpa only [hi,show (i.val+1)%2 = 0 by omega,↓reduceIte,Equiv.refl_apply]
      using ((h i).1 j hj).symm
  have front_eq (i : Fin 8) (j) (hj : j ∈ color (mark m) b) :
      f (i,gate m i.val j) = f (pins j).1 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ t ih =>
      have hl := he (.inr (t,lane m (t.val+1) j)) (by simpa [color,track] using hj)
      exact hl.symm.trans ((local_eq _ j hj).symm.trans ih)
  constructor
  · intro j hj
    exact (front_eq 7 j hj).symm.trans (local_eq 7 j hj)
  rintro ⟨i,w⟩
  obtain ⟨j,hj,hf⟩ := (h i).2 w
  refine ⟨j,hj,hf.trans (Eq.trans ?_ (front_eq i j hj))⟩
  by_cases hi : i.val % 2 = 0
  · simp [gate,lane,portAt,hi]
  simpa [gate,lane,portAt,hi] using (h i).1 j hj

/-- The same insertion supports each choice of three nonconstant binary rows. -/
theorem passage {s : Fin 3 → Fin 3 → Bool} (hm : ∀ t, PathSubtour.Nonconstant (s t)) :
    ∃ r, Passage road pins s r := by
  choose m z hz using fun t => pick_pin _ (hm t)
  let r t e := track (m t) e ^^ z t
  have h (x y b : Bool) : (x ^^ y) = b ↔ x = (b ^^ y) := by revert x y b; decide
  have hs t b : color (s t) b = color (mark (m t)) (b ^^ z t) := by
    ext i
    simp [color,hz,h]
  have hr t b : color (r t) b = color (track (m t)) (b ^^ z t) := by
    ext i
    simp [color,r,h]
  refine ⟨r,?_,?_,fun f => pin_cost f⟩
  · intro t b f
    rw [hs,hr]
    exact row_degree _ _ f
  intro Y t b f
  rw [hs,hr]
  exact row_paths _ _ f

#print axioms row_paths
#print axioms passage

end
end RailBridge.OddRing
