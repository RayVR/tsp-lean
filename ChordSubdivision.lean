import ChordCover
import TurnIncrement
import FractionalSubdivision

/-!
# Subdivision of a unit edge

Put a new city of degree two on a unit edge.
This operation keeps subtour feasibility and keeps a walk cover at the same `k`.
Each walk gives the two new edges the multiplicity of the initial unit edge.
-/

namespace ChordLift

open Finset FractionalCuts RailBridge.Subdivision

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Put a city of degree two on the edge between `u` and `v`. -/
def unitSplit (x : V → V → ℝ) (u v : V) : Option V → Option V → ℝ :=
  FractionalCuts.subdivide x (edgeInd u v)

private lemma sum_edgeInd_eq_ite {u v : V} (huv : u ≠ v) (a : V) :
    (∑ b, edgeInd u v a b) = if a = u ∨ a = v then 1 else 0 := by
  rw [sum_edgeInd]
  by_cases hau : a = u <;> by_cases hav : a = v <;>
    simp [hau, hav, huv, huv.symm]

omit [Fintype V] in
private lemma edgeInd_eq_ite {u v : V} (huv : u ≠ v) (a b : V) :
    edgeInd u v a b = if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 1 else 0 := by
  unfold edgeInd
  by_cases h1 : a = u ∧ b = v <;> by_cases h2 : a = v ∧ b = u <;>
    simp [h1, h2, huv, huv.symm]

private lemma unit_ne {x : V → V → ℝ} (hx : SubtourFeasible x) {u v : V} (he : x u v = 1) :
    u ≠ v := by
  rintro rfl
  linarith [hx.diag_zero u]

/-- Subdivision of a unit edge keeps subtour feasibility. -/
theorem unitSplit_feasible {x : V → V → ℝ} (hx : SubtourFeasible x) {u v : V}
    (he : x u v = 1) : SubtourFeasible (unitSplit x u v) := by
  have huv := unit_ne hx he
  apply FractionalCuts.subdivide_feasible x (edgeInd u v) hx
    (edgeInd_symm u v) (edgeInd_nonneg u v)
  · intro a b
    rw [edgeInd_eq_ite huv]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he.ge
      · rw [hx.symm]
        exact he.ge
    · exact hx.nonneg a b
  · simp only [sum_edgeInd, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    norm_num

private def splitWalk (u v : V) (w : V → V → ℕ) : Option V → Option V → ℕ
  | none, none => 0
  | none, some a => if a = u ∨ a = v then w u v else 0
  | some a, none => if a = u ∨ a = v then w u v else 0
  | some a, some b => if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 0 else w a b

private lemma railCut_eq_sum {W : Type} [Fintype W] (w : W → W → ℕ) (c : W → Bool) :
    railCut w c = ∑ p, ∑ q, if c p = true ∧ c q = false then w p q else 0 := by
  unfold railCut
  simp only [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : c p = true <;> simp [hp]

private lemma sum_pair {u v : V} (huv : u ≠ v) (g : V → ℕ) :
    (∑ a, if a = u ∨ a = v then g a else 0) = g u + g v := by
  have ht (a : V) : (if a = u ∨ a = v then g a else 0) =
      (if a = u then g a else 0) + (if a = v then g a else 0) := by
    by_cases hau : a = u <;> by_cases hav : a = v <;>
      simp [hau, hav, huv, huv.symm]
  simp [ht, sum_add_distrib]

private lemma railCut_splitWalk {u v : V} (huv : u ≠ v) {w : V → V → ℕ}
    (hw : ∀ a b, w a b = w b a) (c : Option V → Bool) :
    railCut (splitWalk u v w) c =
      railCut w (fun a => c (some a)) +
        if c none ≠ c (some u) ∧ c none ≠ c (some v) then 2 * w u v else 0 := by
  let cr : Bool → Bool → ℕ → ℕ := fun b₁ b₂ m => if b₁ = true ∧ b₂ = false then m else 0
  let c₀ : V → Bool := fun a => c (some a)
  let S := ∑ a, ∑ b, cr (c₀ a) (c₀ b) (splitWalk u v w (some a) (some b))
  have hcr (b₁ b₂ : Bool) (P : Prop) [Decidable P] (m : ℕ) :
      cr b₁ b₂ (if P then m else 0) = if P then cr b₁ b₂ m else 0 := by
    split_ifs <;> simp [cr]
  have h1 : (∑ b, cr (c none) (c₀ b) (splitWalk u v w none (some b))) =
      cr (c none) (c₀ u) (w u v) + cr (c none) (c₀ v) (w u v) := by
    simp only [splitWalk, hcr]
    exact sum_pair huv (fun b => cr (c none) (c₀ b) (w u v))
  have h2 : (∑ a, cr (c₀ a) (c none) (splitWalk u v w (some a) none)) =
      cr (c₀ u) (c none) (w u v) + cr (c₀ v) (c none) (w u v) := by
    simp only [splitWalk, hcr]
    exact sum_pair huv (fun a => cr (c₀ a) (c none) (w u v))
  have h3 : S + cr (c₀ u) (c₀ v) (w u v) + cr (c₀ v) (c₀ u) (w u v) = railCut w c₀ := by
    rw [railCut_eq_sum]
    have ht (a b : V) :
        cr (c₀ a) (c₀ b) (splitWalk u v w (some a) (some b)) +
        (if a = u ∧ b = v then cr (c₀ u) (c₀ v) (w u v) else 0) +
        (if a = v ∧ b = u then cr (c₀ v) (c₀ u) (w u v) else 0) =
        cr (c₀ a) (c₀ b) (w a b) := by
      by_cases h1 : a = u ∧ b = v
      · have h2 : ¬(a = v ∧ b = u) := fun h => huv (h1.1.symm.trans h.1)
        rcases h1 with ⟨rfl, rfl⟩
        simp [splitWalk, cr, h2]
      · by_cases h2 : a = v ∧ b = u
        · rcases h2 with ⟨rfl, rfl⟩
          simp [splitWalk, cr, h1, hw]
        · simp [splitWalk, h1, h2]
    have hs := sum_congr (s₁ := univ) rfl fun a _ =>
      sum_congr (s₁ := univ) rfl fun b _ => ht a b
    have hsum (p q : V) (m : ℕ) : (∑ a, ∑ b, if a = p ∧ b = q then m else 0) = m := by
      simp [ite_and]
    simp only [sum_add_distrib, hsum] at hs
    exact hs
  have hnew : railCut (splitWalk u v w) c =
      cr (c none) (c₀ u) (w u v) + cr (c none) (c₀ v) (w u v) +
      (cr (c₀ u) (c none) (w u v) + cr (c₀ v) (c none) (w u v)) + S := by
    rw [railCut_eq_sum]
    change (∑ p : Option V, ∑ q : Option V, cr (c p) (c q) (splitWalk u v w p q)) = _
    rw [Fintype.sum_option]
    simp only [Fintype.sum_option, sum_add_distrib]
    have h0 : cr (c none) (c none) (splitWalk u v w none none) = 0 := by simp [splitWalk, cr]
    rw [h0, zero_add]
    change (∑ b, cr (c none) (c₀ b) (splitWalk u v w none (some b))) +
      ((∑ a, cr (c₀ a) (c none) (splitWalk u v w (some a) none)) + S) = _
    rw [h1, h2]
    omega
  rw [hnew, ← h3]
  change _ = _ + if c none ≠ c₀ u ∧ c none ≠ c₀ v then 2 * w u v else 0
  cases c none <;> cases c₀ u <;> cases c₀ v <;> simp [cr] <;> omega

/-- Subdivision of a unit edge keeps a walk cover at the same `k`. -/
theorem Cover.subdivide {x : V → V → ℝ} {k : ℕ} {f : Fin (3*k) → V → V → ℕ}
    (hf : Cover x k f) (hx : SubtourFeasible x) {u v : V} (he : x u v = 1) :
    ∃ g, Cover (unitSplit x u v) k g := by
  have huv := unit_ne hx he
  have hvu : x v u = 1 := by rw [hx.symm, he]
  refine ⟨fun j => splitWalk u v (f j), ?_, ?_, ?_, ?_⟩
  · intro j a b
    cases a with
    | none => cases b <;> rfl
    | some a =>
      cases b with
      | none => rfl
      | some b =>
        simp only [splitWalk, hf.symm j a b]
        have hiff : ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ↔
            ((b = u ∧ a = v) ∨ (b = v ∧ a = u)) := by tauto
        simp only [hiff]
  · intro j c hc
    rw [railCut_splitWalk huv (hf.symm j) c]
    let c₀ : V → Bool := fun a => c (some a)
    change 2 ≤ railCut (f j) c₀ + _ ∧ Even (railCut (f j) c₀ + _)
    by_cases hnc : PathSubtour.Nonconstant c₀
    · obtain ⟨hge, hev⟩ := hf.cut j c₀ hnc
      refine ⟨by omega, hev.add ?_⟩
      split_ifs
      · exact even_two_mul _
      · exact Even.zero
    · have hconst : ∀ a b, c₀ a = c₀ b := fun a b => by_contra fun h => hnc ⟨a, b, h⟩
      have hzero : railCut (f j) c₀ = 0 := by
        rw [railCut_eq_sum]
        refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
        split_ifs with h
        · exfalso
          have := hconst a b
          rw [h.1, h.2] at this
          exact Bool.noConfusion this
        · rfl
      obtain ⟨p, q, hpq⟩ := hc
      have hne (a : V) : c none ≠ c₀ a := by
        cases p with
        | none =>
          cases q with
          | none => exact (hpq rfl).elim
          | some b => rwa [hconst a b]
        | some b =>
          cases q with
          | none =>
            rw [hconst a b]
            exact hpq.symm
          | some d => exact (hpq (hconst b d)).elim
      have hpos := hf.unit j u v he
      rw [hzero, zero_add, if_pos ⟨hne u, hne v⟩]
      exact ⟨by omega, even_two_mul _⟩
  · intro a b
    have hside (t : V) :
        ((∑ j, (if t = u ∨ t = v then f j u v else 0) : ℕ) : ℝ) ≤
          4 * (k : ℝ) * (∑ w, edgeInd u v t w) := by
      rw [sum_edgeInd_eq_ite huv]
      split_ifs
      · simpa [he] using hf.bound u v
      · simp
    cases a with
    | none =>
      cases b with
      | none => simp [unitSplit, FractionalCuts.subdivide, splitWalk]
      | some b => simpa [unitSplit, FractionalCuts.subdivide, splitWalk] using hside b
    | some a =>
      cases b with
      | none => simpa [unitSplit, FractionalCuts.subdivide, splitWalk] using hside a
      | some b =>
        simp only [unitSplit, FractionalCuts.subdivide, splitWalk, edgeInd_eq_ite huv]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [he, hvu]
        · simpa using hf.bound a b
  · intro j a b h1
    have hside (t : V) (ht : (∑ w, edgeInd u v t w) = 1) :
        0 < if t = u ∨ t = v then f j u v else 0 := by
      rw [sum_edgeInd_eq_ite huv] at ht
      split_ifs with h
      · exact hf.unit j u v he
      · rw [if_neg h] at ht
        norm_num at ht
    cases a with
    | none =>
      cases b with
      | none =>
        simp [unitSplit, FractionalCuts.subdivide] at h1
      | some b =>
        exact hside b (by simpa [unitSplit, FractionalCuts.subdivide] using h1)
    | some a =>
      cases b with
      | none =>
        exact hside a (by simpa [unitSplit, FractionalCuts.subdivide] using h1)
      | some b =>
        simp only [unitSplit, FractionalCuts.subdivide, edgeInd_eq_ite huv] at h1
        simp only [splitWalk]
        split_ifs with h
        · exfalso
          rw [if_pos h] at h1
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
        · rw [if_neg h, sub_zero] at h1
          exact hf.unit j a b h1

#print axioms unitSplit_feasible
#print axioms Cover.subdivide

end
end ChordLift
