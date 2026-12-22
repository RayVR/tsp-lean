import BlockVisits
import CableStar

/-!
# Projection of an even walk to the core

The core edges with odd use on each side give an even set.
The edges with positive even use on each side can connect its components.
Each such edge needs a second visit to its shared vertex.
-/

namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.Branch
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {d : B × Fin 3 ≃ E × Bool} {x : B × Link → ℕ}

theorem project_visits (hd : Distinct d)
    (hc : Connected (network d piece) (univ.filter fun a => 0 < x a))
    (he : ∀ v, Even (∑ a ∈ star (network d piece) v, x a)) :
    ∃ A R : Finset E, (∀ b, Even (A ∩ star (cable d) b).card) ∧
      Connected (cable d) (A ∪ R) ∧
      ∀ e ∈ R, 4 ≤ ∑ a ∈ star (network d piece) (.inl e), x a := by
  let A := univ.filter fun e => sideCount d x e false % 2 = 1
  let R := univ.filter fun e => 4 ≤ sideCount d x e false + sideCount d x e true
  have hp (e : E) := he (.inl e)
  simp only [shared_degree,Nat.even_iff] at hp
  refine ⟨A,R,?_,?_,fun e h => by rw [shared_degree]; exact (mem_filter.mp h).2⟩
  · have hval (e : E) (u : Bool) :
        (if e ∈ A then 1 else 0) = sideCount d x e u % 2 := by
      simp only [A,mem_filter,mem_univ,true_and]
      have := hp e
      cases u <;> split <;> omega
    intro b
    rw [cable_degree hd]
    have hj (j : Fin 3) :
        (if (d (b,j)).1 ∈ A then 1 else 0) = usesPort x (b,j) % 2 := by
      simpa [sideCount] using hval (d (b,j)).1 (d (b,j)).2
    simp only [hj,Nat.even_iff,Fin.sum_univ_three]
    have he' := local_total he b
    rw [Nat.even_iff,Fin.sum_univ_three] at he'
    omega
  · apply core_connected hc
    intro e h₀ h₁
    simp only [A,R,mem_union,mem_filter,mem_univ,true_and]
    have := hp e
    omega

omit [Fintype B] in
/-- A connected even edge set in a loopless cubic graph is a spanning cycle. -/
theorem cubic_cycle (hd : Distinct d) {A : Finset E}
    (hc : Connected (cable d) A) (he : ∀ b, Even (A ∩ star (cable d) b).card) (b : B) :
    (A ∩ star (cable d) b).card = 2 := by
  have hlo : 0 < (A ∩ star (cable d) b).card := by
    by_contra hn
    have hall := hc (fun u => decide (u = b)) (fun e he' => by
      by_contra h
      exact hn (card_pos.mpr ⟨e,mem_inter.mpr ⟨he',mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩))
    have hb (u : B) : u = b := of_decide_eq_true (by simpa using hall u b)
    let e := (d (b,0)).1
    exact cable_ne hd e ((hb _).trans (hb _).symm)
  have hhi : (A ∩ star (cable d) b).card ≤ 3 := by
    apply (card_le_card inter_subset_right).trans
    rw [cable_star hd,card_image_of_injective _ (hd b),card_univ,Fintype.card_fin]
  have := Nat.even_iff.mp (he b)
  omega

/-- One visit to each shared vertex forces a spanning cycle in the core. -/
theorem cycle_of_single_visits (hd : Distinct d)
    (hc : Connected (network d piece) (univ.filter fun a => 0 < x a))
    (he : ∀ v, Even (∑ a ∈ star (network d piece) v, x a))
    (hs : ∀ e, (∑ a ∈ star (network d piece) (.inl e), x a) ≤ 2) :
    ∃ A : Finset E, Connected (cable d) A ∧ ∀ b, (A ∩ star (cable d) b).card = 2 := by
  obtain ⟨A,R,ha,hc',hr⟩ := project_visits hd hc he
  have hR : R = ∅ := by
    ext e
    simp
    intro h
    exact (show ¬ (4 : ℕ) ≤ 2 by decide) ((hr e h).trans (hs e))
  rw [hR,union_empty] at hc'
  exact ⟨A,hc',cubic_cycle hd hc' ha⟩

#print axioms project_visits
#print axioms cubic_cycle
#print axioms cycle_of_single_visits

end
end Petersen.Blocks
