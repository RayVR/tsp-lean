import SixBlocks.TurnCuts

/-!
# Keep six edges on all cuts between blocks

At each city select one of the two allowed pairings.
Even cut sizes imply that only tight cuts can block a choice.
Two such cuts at different splits would violate submodularity.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B D K : Type} [Fintype B] [Fintype D] [Fintype K]
    {a : B × Hub ≃ (D ⊕ K × Bool) × Bool}

variable [DecidableEq K] {s : K → Option Bool} {i : K}

omit [Fintype B] in
private theorem width_change (a : B × Hub ≃ (D ⊕ K × Bool) × Bool)
    (hi : s i = none) (b : Bool) (f : B → Bool) :
    let x := fun t h => f (touch a i t h)
    width a (Function.update s i (some b)) f + gate none x =
      width a s f + gate (some b) x := by
  let G (r : K → Option Bool) (j) := gate (r j) (fun t h => f (touch a j t h))
  have he : (∑ j ∈ univ.erase i, G (Function.update s i (some b)) j) =
      ∑ j ∈ univ.erase i, G s j := by
    refine sum_congr rfl fun j hj => ?_
    simp [G,Function.update_of_ne (mem_erase.mp hj).1]
  have hw (r) : width a r f = boundary (fun e : D => baseSix a (.inl e)) f +
      ((∑ j ∈ univ.erase i, G r j) + G r i) := by
    rw [sum_erase_add _ _ (mem_univ i)]
    rfl
  intro x
  rw [hw,hw,he]
  simp only [G,Function.update_self,hi,x]
  omega

omit [Fintype B] in
theorem turn_choice (hi : s i = none)
    (hw : ∀ f, PathSubtour.Nonconstant f → 6 ≤ width a s f ∧ Even (width a s f)) :
    ∃ b : Bool, ∀ f, PathSubtour.Nonconstant f →
      6 ≤ width a (Function.update s i (some b)) f ∧
      Even (width a (Function.update s i (some b)) f) := by
  by_contra! hn
  have bad (b : Bool) : ∃ f, PathSubtour.Nonconstant f ∧ width a s f = 6 ∧
      gate (some b) (fun t h => f (touch a i t h)) <
        gate none (fun t h => f (touch a i t h)) := by
    obtain ⟨f,hf,h⟩ := hn b
    have h₀ := width_change a hi b f
    have h₁ := hw f hf
    have h₂ := Nat.even_iff.mp h₁.2
    have h₃ := gate_loss (fun t h => f (touch a i t h)) b
    simp only [Nat.even_iff] at h
    exact ⟨f,hf,by omega,by omega⟩
  obtain ⟨f,_,hf,h₁⟩ := bad false
  obtain ⟨g,_,hg,h₂⟩ := bad true
  obtain ⟨hu,hv,h⟩ := strict_width hi h₁ h₂
  have := (hw _ hu).1
  have := (hw _ hv).1
  omega

omit [Fintype B] in
theorem turn_choices (U : Finset K) (hu : ∀ i, s i = none ↔ i ∈ U)
    (hw : ∀ f, PathSubtour.Nonconstant f → 6 ≤ width a s f ∧ Even (width a s f)) :
    ∃ p : K → Bool, ∀ f, PathSubtour.Nonconstant f → 6 ≤ width a (fun i => some (p i)) f := by
  induction U using Finset.induction_on generalizing s with
  | empty =>
    let p (i) := (s i).getD false
    have hp : (fun i => some (p i)) = s := by
      funext i
      have h := hu i
      cases hi : s i <;> simp_all [p]
    exact ⟨p,fun f hf => by rw [hp]; exact (hw f hf).1⟩
  | @insert i U hi ih =>
    obtain ⟨b,hb⟩ := turn_choice ((hu i).mpr (mem_insert_self _ _)) hw
    refine ih (s := Function.update s i (some b)) ?_ hb
    intro j
    by_cases h : j = i
    · subst j
      simp [hi]
    simp [Function.update_of_ne h,hu,h]

#print axioms turn_choice
#print axioms turn_choices

end
end RailBridge.SixBlock
