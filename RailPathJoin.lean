import JoinPathRegion
import RailPatchTours
import RailContactMass

/-!
# A prescribed exterior at two paths

The two paths can have different lengths. The four external contacts
have a mean of two thirds each. This test gives two tours per exterior
state, with no change to the exterior graph before the shortcuts.
-/

namespace RailBridge.Join.TwoRails

open Finset TSPRealTours

noncomputable section

variable {X I : Type} [Fintype I]
    {F : I → Type} [∀ i, Fintype (F i)]
    {t : I → Fin 7} {p : I → ℝ} {q : Fin 7 → ℝ}
    (d : ∀ i, F i → X × X) (B : Bool × Bool → X)
    (hp : ∀ j, (∑ i, if t i = j then p i else 0) = q j)
    (hw : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)

variable [Fintype X] [DecidableEq X]

open Classical in
include hp hw ht in
theorem path_tours (L : Bool → ℕ)
    (hd : ∀ i, Attached (d i) (B ∘ corner (t i)))
    (hm : ∀ w : Bool × Bool → ℝ, (∑ i, p i * ∑ j, w (corner (t i) j)) = 2/3 * ∑ z, w z)
    (hz : q 0 + (∑ i, if t i = 6 ∧ Obstructs (d i) (B ∘ corner (t i)) (split (t i))
      then p i else 0) ≤ 1/3)
    (v : (Σ r, Fin (L r + 1)) ⊕ X) :
    ∃ l : I → Bool → List ((Σ r, Fin (L r + 1)) ⊕ X), (∀ i u, IsTour v (l i u)) ∧
      ∀ c : ((Σ r, Fin (L r + 1)) ⊕ X) → ((Σ r, Fin (L r + 1)) ⊕ X) → ℝ,
      (∀ x y, c x y = c y x) → (∀ x, c x x = 0) → (∀ x y, 0 ≤ c x y) →
        (∀ x y z, c x z ≤ c x y + c y z) →
      (∑ i, ∑ u, p i / 2 * pathCost c v (l i u) v) ≤
        4/3 * (∑ r, ∑ j : Fin (L r), c (.inl ⟨r,j.castSucc⟩) (.inl ⟨r,j.succ⟩)) +
        2/3 * (∑ s, c (.inl ⟨false,pathTip (L false) s⟩) (.inl ⟨true,pathTip (L true) s⟩)) +
        (∑ i, p i * ∑ x, c (.inr (d i x).1) (.inr (d i x).2)) +
        2/3 * ∑ z, c (.inl ⟨z.1,pathTip (L z.1) z.2⟩) (.inr (B z)) := by
  obtain ⟨h₀,h₂,_,h₆⟩ := (contacts_iff hp ht).mp hm
  obtain ⟨l, hl, hcost⟩ := patch_tours (W := fun r => Fin (L r + 1)) (D := fun r => Fin (L r))
    (fun r => pathStep (L r)) (fun r => pathTip (L r)) (fun r => path_connected (L r))
    (fun r => path_parity (L r)) d (fun i => B ∘ corner (t i)) hd
    hp hw ht h₀ h₂ h₆ hz v
  refine ⟨l,hl,fun c hs hdiag hn htri => ?_⟩
  refine (hcost c hs hdiag hn htri).trans_eq ?_
  let w := fun z : Bool × Bool => c (.inl ⟨z.1,pathTip (L z.1) z.2⟩) (.inr (B z))
  rw [← hm w, add_assoc]
  simp only [contacts, tip, pathStep, Function.comp_apply, mul_add, sum_add_distrib, w]
  ring

#print axioms path_tours

end
end RailBridge.Join.TwoRails
