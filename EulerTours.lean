import EulerParts

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)} {U : V → V × Bool → ZMod 2}


private theorem either (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem part_compl (R : Equiv.Perm (V × Bool)) (x : V × Bool → ZMod 2) :
    (part R x 0)ᶜ = part R x 1 := by
  ext p
  rcases either (x (R p)) with h | h <;> simp [part, h]

theorem sides (U : V → V × Bool → ZMod 2) (D : Finset V) :
    side U D 0 ∪ side U D 1 = univ ∧ side U D 0 ∩ side U D 1 = reach U D := by
  constructor <;> ext v <;>
    rcases either (code U D (v,false)) with h | h <;> simp [side, h]

end RailBridge.Chords

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)} {U : V → V × Bool → ZMod 2}


theorem connected_iff (hr : Single R) (hU : Columns R U) {D : Finset V}
    (hne : D.Nonempty) :
    (∀ b, ConnectedExcept (edge R) (part R (code U D) b) (side U D b)ᶜ) ↔
      Determined U D :=
  ⟨determined_of_connected hU, fun h => h.connected hne hr hU⟩

/-- The two components cover all vertices. Their intersection is the specified set. -/
theorem components (hr : Single R) (hU : Columns R U) {D : Finset V}
    (hne : D.Nonempty) (hd : Determined U D) :
    ∃ (S : Finset (V × Bool)) (A B : Finset V),
      EvenState (edge R) S ∧ EvenState (edge R) Sᶜ ∧
      ConnectedExcept (edge R) S Aᶜ ∧ ConnectedExcept (edge R) Sᶜ Bᶜ ∧
      A ∪ B = univ ∧ A ∩ B = reach U D := by
  refine ⟨part R (code U D) 0, side U D 0, side U D 1, ?_⟩
  rw [part_compl]
  exact ⟨code_even hU D 0, code_even hU D 1,
    hd.connected hne hr hU 0,
    hd.connected hne hr hU 1, sides U D⟩

#print axioms components

end RailBridge.Chords

/-!
# Minimum cut of 4 on the Euler circuit

Each nonconstant Boolean function has a boundary of size four or more.
-/

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)} {U : V → V × Bool → ZMod 2}

open FractionalCuts

/-- The subtour inequalities give a lower bound of four for each proper cut. -/
theorem four_cut {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hc : ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      objective c x = (∑ p, c p.1 (R p).1) / 2) :
    ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary (edge R) f := by
  intro f hf
  let S := univ.filter fun i => f i = true
  obtain ⟨u, v, huv⟩ := hf
  have hS (i : V) : decide (i ∈ S) = f i := by simp [S]
  have hn : S.Nonempty := by
    by_cases hu : f u = true
    · exact ⟨u, by simp [S, hu]⟩
    · exact ⟨v, by cases h : f v <;> simp_all [S]⟩
  have hp : S ≠ univ := by
    intro he
    simp [he] at hS
    exact huv ((hS u).trans (hS v).symm)
  let c : V → V → ℝ := fun i j => (jump (f i) (f j) : ℝ)
  have hcd : c = CutObjectives.delta S := by
    funext i j
    simp only [c, CutObjectives.delta, jump, hS]
    by_cases hij : f i = f j <;> simp [hij]
  have hsym (i j : V) : c i j = c j i := by
    rw [hcd]
    exact CutObjectives.delta_symm S i j
  have hbd : (boundary (edge R) f : ℝ) = ∑ p, c p.1 (R p).1 := by
    simp [boundary, edge, c]
  have ho := hc c hsym
  rw [← hbd, hcd, CutObjectives.objective_delta hx.symm S] at ho
  have ht := hx.subtour S hn hp
  exact_mod_cast (show (4 : ℝ) ≤ boundary (edge R) f by linarith)

#print axioms four_cut

end RailBridge.Chords

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)} {U : V → V × Bool → ZMod 2}

open FractionalCuts TSPRealTours

/-- A choice of vertices for each price vector suffices for one distribution of tours.
The Euler circuit and its columns stay fixed for all prices. -/
theorem half_tours [Nontrivial V] (r : V) {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hd : ∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = (m : ℝ))
    (hprice : ∀ (R : Equiv.Perm (V × Bool)) (U : V → V × Bool → ZMod 2),
      (∀ p, p.1 ≠ (R p).1) → Single R → Columns R U →
      (∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary (edge R) f) →
      ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → ∃ D : Finset V, D.Nonempty ∧ Determined U D ∧
        2 / 3 * (∑ v, w v) ≤ ∑ v ∈ reach U D, w v) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ 4 / 3 * objective c x := by
  obtain ⟨R, hmove, hr, he⟩ := half_support_single_rotation hx hd
  obtain ⟨U, hu⟩ := Single.columns hr
  have hc := four_cut hx he
  have hpr := hprice R U hmove hr hu hc
  obtain ⟨A, hA, q, l, hq, hsum, hl, hcost⟩ := two_components_tours r hc (by
    intro w hw
    obtain ⟨D, hn, hdet, hp⟩ := hpr w hw
    obtain ⟨S, A, B, hs, ht, ha, hb, hun, hi⟩ := components hr hu hn hdet
    exact ⟨S, A, B, hs, ht, ha, hb, hun, hi.symm ▸ hp⟩)
  refine ⟨A, hA, q, l, hq, hsum, hl, ?_⟩
  intro c hs hz hn ht
  have h := hcost c hs hz hn ht
  rw [graphPoint_cost _ _ _ hs] at h
  rw [he c hs]
  convert h using 1
  simp only [edge, Nat.cast_ofNat]
  ring

#print axioms half_tours

end RailBridge.Chords
