import CubicTight
import ArcLabels

/-!
# Tight matching labels on three-edge cuts

Each perfect matching in a uniform list uses one edge of each three-edge cut.
An index bijection with `Fin (3 * k)` gives a uniform list of edge sets for all cut triples.
-/

namespace PortArcs

open Finset RailBridge Hexagon

variable {U E : Type} [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]

/-- Three different edges that are the only edges across one Boolean cut. -/
def cutTriple (w : Hexagon.Wiring U E) (a b c : E) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ g : U → Bool, ∀ e,
    g (w.ends e).1 ≠ g (w.ends e).2 ↔ e = a ∨ e = b ∨ e = c

/-- A 3-edge-connected cubic wiring has `3 * k` edge sets that use one edge of each cut triple. -/
theorem cut_label_law (w : Hexagon.Wiring U E) [Nonempty E]
    (hc : ∀ f : U → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f) :
    ∃ (k : ℕ) (_ : 0 < k) (F : Fin (3*k) → Finset E),
      (∀ e, (univ.filter fun j => e ∈ F j).card = k) ∧
      ∀ j a b c, cutTriple w a b c →
        (if a ∈ F j then 1 else 0) + (if b ∈ F j then 1 else 0) +
          (if c ∈ F j then 1 else 0) = (1:ℕ) := by
  obtain ⟨J, _, _, F₀, hp, hf⟩ := Hexagon.matching_law w hc
  obtain ⟨e₀⟩ := ‹Nonempty E›
  let k : ℕ := (univ.filter fun j => e₀ ∈ F₀ j).card
  have hcard : Fintype.card J = 3 * k := (hf e₀).symm
  have hk : 0 < k := by
    have hpos : 0 < Fintype.card J := Fintype.card_pos
    omega
  let σ : J ≃ Fin (3 * k) := Fintype.equivFinOfCardEq hcard
  let F : Fin (3 * k) → Finset E := fun j => F₀ (σ.symm j)
  refine ⟨k, hk, F, ?_, ?_⟩
  · intro e
    have hsum : (univ.filter fun j : Fin (3 * k) => e ∈ F j).card =
        (univ.filter fun j : J => e ∈ F₀ j).card := by
      simp only [card_filter, F]
      exact Equiv.sum_comp σ.symm (fun j => if e ∈ F₀ j then 1 else 0)
    have hfe := hf e
    omega
  · intro j a b c ⟨hab, hac, hbc, g, hg⟩
    let S : Finset E := {a, b, c}
    have hjump (e : E) :
        jump (g (w.ends e).1) (g (w.ends e).2) = if e ∈ S then 1 else 0 := by
      have hmem : e ∈ S ↔ g (w.ends e).1 ≠ g (w.ends e).2 := by
        simp [S, hg e]
      by_cases he : e ∈ S
      · have hne : g (w.ends e).1 ≠ g (w.ends e).2 := hmem.mp he
        simp [jump, he, hne]
      · have heq : g (w.ends e).1 = g (w.ends e).2 := not_not.mp (mt hmem.mpr he)
        simp [jump, he, heq]
    have h3 : boundary w.ends g = 3 := by
      rw [boundary]
      simp_rw [hjump]
      rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]
      simp [S, hab, hac, hbc]
    have ht := (Hexagon.tight_matching w F₀ hp hf g h3 (σ.symm j)).1
    have hmatch :
        (∑ e : E, if e ∈ F j then jump (g (w.ends e).1) (g (w.ends e).2) else 0) =
          ∑ e ∈ S, if e ∈ F j then 1 else 0 := by
      calc
        (∑ e : E, if e ∈ F j then jump (g (w.ends e).1) (g (w.ends e).2) else 0)
            = ∑ e : E, if e ∈ S then (if e ∈ F j then 1 else 0) else 0 := by
              refine sum_congr rfl fun e _ => ?_
              rw [hjump e]
              by_cases hs : e ∈ S <;> by_cases hm : e ∈ F j <;> simp [hs, hm]
        _ = ∑ e ∈ S, if e ∈ F j then 1 else 0 := by
              simp
    have hS :
        (∑ e ∈ S, if e ∈ F j then 1 else 0) =
          (if a ∈ F j then 1 else 0) + (if b ∈ F j then 1 else 0) +
            (if c ∈ F j then 1 else 0) := by
      have ha : a ∉ ({b, c} : Finset E) := by simp [hab, hac]
      have hb : b ∉ ({c} : Finset E) := by simp [hbc]
      rw [show S = insert a (insert b {c}) from rfl,
        sum_insert ha, sum_insert hb, sum_singleton, ← add_assoc]
    rw [← hS, ← hmatch]
    exact ht

omit [Fintype U] [Fintype E] in
/-- Three different edges at one vertex give a cut triple when that vertex has value `true`. -/
theorem incident_cutTriple (w : Hexagon.Wiring U E) (u : U) (a b c : E)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (w.ends a).1 = u ∨ (w.ends a).2 = u)
    (hb : (w.ends b).1 = u ∨ (w.ends b).2 = u)
    (hc : (w.ends c).1 = u ∨ (w.ends c).2 = u) :
    cutTriple w a b c := by
  refine ⟨hab, hac, hbc, fun v => decide (v = u), fun e => ?_⟩
  have hcross (x : E) :
      (decide ((w.ends x).1 = u) ≠ decide ((w.ends x).2 = u)) ↔
        (w.ends x).1 = u ∨ (w.ends x).2 = u := by
    have hd : (w.ends x).1 ≠ (w.ends x).2 := w.distinct x
    by_cases h1 : (w.ends x).1 = u <;> by_cases h2 : (w.ends x).2 = u <;> simp_all
  have hmem (x : E) :
      ((w.ends x).1 = u ∨ (w.ends x).2 = u) →
        x ∈ ({w.edge u 0, w.edge u 1, w.edge u 2} : Finset E) := by
    rintro (h | h)
    · dsimp [Wiring.ends] at h
      have he : w.edge u (w.port (x, false)).2 = x := by
        rw [← h]
        exact w.port_edge x false
      generalize (w.port (x, false)).2 = i at he
      fin_cases i <;> simp [← he]
    · dsimp [Wiring.ends] at h
      have he : w.edge u (w.port (x, true)).2 = x := by
        rw [← h]
        exact w.port_edge x true
      generalize (w.port (x, true)).2 = i at he
      fin_cases i <;> simp [← he]
  have hsub : ({a, b, c} : Finset E) ⊆ {w.edge u 0, w.edge u 1, w.edge u 2} := by
    intro x hx
    rcases by simpa using hx with rfl | rfl | rfl
    · exact hmem x ha
    · exact hmem x hb
    · exact hmem x hc
  have hcard :
      ({w.edge u 0, w.edge u 1, w.edge u 2} : Finset E).card ≤ ({a, b, c} : Finset E).card := by
    have h3 : ({a, b, c} : Finset E).card = 3 := by simp [hab, hac, hbc]
    rw [h3]
    exact le_trans (card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (card_insert_le _ _) (Nat.succ_le_succ (by simp))))
  have heq : ({a, b, c} : Finset E) = {w.edge u 0, w.edge u 1, w.edge u 2} :=
    eq_of_subset_of_card_le hsub hcard
  rw [hcross]
  constructor
  · intro h
    have hm : e ∈ ({a, b, c} : Finset E) := heq ▸ hmem e h
    simpa using hm
  · rintro (rfl | rfl | rfl) <;> assumption

#print axioms cut_label_law
#print axioms incident_cutTriple

open FundamentalMatch FractionalCuts RailBridge.Subdivision

/-- A three-edge cut can supply each triple of labels. The auxiliary graph can be a snark. -/
theorem cut_tours [Nonempty E] {V : Type} [Fintype V] [DecidableEq V] {R : Equiv.Perm V}
    {M : V → V} {B : Finset V} (w : Wiring U E)
    (hc : ∀ f : U → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    (hR : ∀ i, R i ≠ i) (hM : IsMatching M) (hB : Core R M B)
    (c : V → E) (h : Labels R M B c (cutTriple w)) (hn : 3 ≤ Fintype.card V) (r : V) :
    SubtourFeasible (table M R R.symm (1/2)) ∧
      ∃ k : ℕ, 0 < k ∧ WalkBudget (table M R R.symm (1/2)) k ∧
        EqualTours r (table M R R.symm (1/2)) k := by
  obtain ⟨k,hk,F,hf,hex⟩ := cut_label_law w hc
  obtain ⟨hx,hw⟩ := h.tours hk hR hM hB F hf hex hn r
  exact ⟨hx,k,hk,hw⟩

#print axioms cut_tours

end PortArcs
