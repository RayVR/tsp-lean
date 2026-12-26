import LaneBalance
import LaneSteps
import Mathlib.Combinatorics.Pigeonhole

/-!
# A choice for each small label space

Many lanes have the same total label. Choose one of them.
Two other lanes in this class have equal prefix labels for the chosen lane.
Three changes then give a permissible permutation with balanced cycles.
-/

namespace RailBridge.Lanes
open Finset Equiv Equiv.Perm
noncomputable section
local notation "𝔽" => ZMod 2

open Transport

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem balanced_choice {d : Option K × Time K → I → 𝔽} (hd : ∑ v, d v = 0)
    (hn : 2^Fintype.card I * (2^Fintype.card I + 1) < Fintype.card K) :
    ∃ R, Choice (clock K) (clock K * change K) R ∧ BalancedOn R d := by
  have hc : Fintype.card (I → 𝔽) = 2^Fintype.card I := by rw [Fintype.card_fun,ZMod.card]
  rw [← hc] at hn
  obtain ⟨y,hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (total d) hn
  let S := univ.filter fun i => total d i = y
  change Fintype.card (I → 𝔽) + 1 < #S at hy
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #S by omega)
  have hs : #(univ : Finset (I → 𝔽)) < #(S.erase i) := by
    rw [card_erase_of_mem hi,card_univ]
    omega
  obtain ⟨j,hj,k,hk,hjk,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hs
    (f := fun j => initial d i (front (i,j))) (fun _ _ => mem_univ _)
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  have ht (v : K) (hv : v ∈ S) : total d i = total d v :=
    (mem_filter.mp hi).2.trans (mem_filter.mp hv).2.symm
  have hne : front (i,j) ≠ front (i,k) := fun e => hjk (congrArg Prod.snd (front_injective e))
  rcases lt_or_gt_of_ne hne with ha|ha
  · exact ⟨_,route_choice _ _ _,route_balanced hd hji.symm hki.symm hjk ha (ht k hk) he⟩
  exact ⟨_,route_choice _ _ _,route_balanced hd hki.symm hji.symm hjk.symm ha (ht j hj) he.symm⟩

abbrev City (K : Type) [Fintype K] := ((Option K × Time K) × Fin 3) × Fin 3
def straight (K : Type) [Fintype K] := tri (clock K)
def alternate (K : Type) [Fintype K] [DecidableEq K] := bent (clock K) (change K)

theorem city_choice {d : City K → I → 𝔽} (hd : ∑ v, d v = 0)
    (hn : 2^Fintype.card I * (2^Fintype.card I + 1) < Fintype.card K) :
    ∃ R, Choice (tri (straight K)) (tri (alternate K)) R ∧
      (∀ v, R v ≠ v) ∧ BalancedOn R d := by
  obtain ⟨R,hR,hb⟩ := balanced_choice (collapse_zero (collapse_zero hd)) hn
  exact ⟨_,tri_choice (bent_choice hR),tri_ne _,tri_balanced (tri_balanced hb)⟩

#print axioms balanced_choice
#print axioms city_choice

end
end RailBridge.Lanes
