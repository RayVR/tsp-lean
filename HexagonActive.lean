import CubicFairCycles

/-!
# Active vertices and light bits for a matching

Each matching edge has one active endpoint.
One bit choice and a cycle family make each vertex active on half of the indices.
Each inactive vertex gives equal views on its two other slots.
-/

namespace Hexagon

open Finset RailBridge

private theorem port_symm_matching {V E : Type} (w : Wiring V E)
    (P : Finset E) (h : V → Slot) (hp : ∀ v i, w.edge v i ∈ P ↔ i = h v)
    (e : E) (he : e ∈ P) (s : Bool) :
    w.port.symm ((w.port (e, s)).1, h (w.port (e, s)).1) = (e, s) := by
  have hi : (w.port (e, s)).2 = h (w.port (e, s)).1 := by
    rw [← hp]
    rwa [w.port_edge e s]
  rw [← hi, Prod.mk.eta, Equiv.symm_apply_apply]

private theorem xor_slots (f : Slot → Bool) (s : Slot) :
    ((f 0 ^^ f 1) ^^ f 2) = (f s ^^ (f (s + 1) ^^ f (s + 2))) := by
  have h01 : (0 : Slot) + 1 = 1 := rfl
  have h02 : (0 : Slot) + 2 = 2 := rfl
  have h11 : (1 : Slot) + 1 = 2 := rfl
  have h12 : (1 : Slot) + 2 = 0 := rfl
  have h21 : (2 : Slot) + 1 = 0 := rfl
  have h22 : (2 : Slot) + 2 = 1 := rfl
  match s with
  | 0 => rw [h01, h02]; cases f 0 <;> cases f 1 <;> cases f 2 <;> rfl
  | 1 => rw [h11, h12]; cases f 0 <;> cases f 1 <;> cases f 2 <;> rfl
  | 2 => rw [h21, h22]; cases f 0 <;> cases f 1 <;> cases f 2 <;> rfl

private theorem view_eq_of_xor (bz x y1 y2 f1 f2 : Bool)
    (hA : (bz ^^ x) = false)
    (hsum : (x ^^ (y1 ^^ y2)) = (bz ^^ (f1 ^^ f2))) :
    (y1 ^^ f1) = (y2 ^^ f2) := by
  cases bz <;> cases x <;> cases y1 <;> cases y2 <;> cases f1 <;> cases f2 <;> simp_all

private theorem card_xor_const {K : Type} [Fintype K] (g : K → Bool) (t : Bool)
    (hg : 2 * (univ.filter fun k => g k = true).card = Fintype.card K) :
    2 * (univ.filter fun k => (t ^^ g k) = true).card = Fintype.card K := by
  cases t
  · simpa using hg
  · have hsum : (univ.filter fun k => g k = true).card +
        (univ.filter fun k => (!g k) = true).card = Fintype.card K := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ k, (if g k = true then 1 else 0) + (if (!g k) = true then 1 else 0) = 1 := by
        intro k
        cases g k <;> rfl
      simp only [h1, sum_const, card_univ, smul_eq_mul, mul_one]
    have hcard : (univ.filter fun k => (true ^^ g k) = true).card =
        (univ.filter fun k => (!g k) = true).card := by
      simp
    omega

/-- A finite law of active vertices and light bits for a matching `P`. -/
theorem Wiring.active_law {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [Nonempty V]
    (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    (P : Finset E) (h : V → Slot) (hp : ∀ v i, w.edge v i ∈ P ↔ i = h v) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (A : J → V → Bool) (r : J → E → Bool),
      (∀ j e, e ∈ P → A j (w.ends e).1 ≠ A j (w.ends e).2) ∧
      (∀ v, 2 * (univ.filter fun j => A j v = true).card = Fintype.card J) ∧
      (∀ j v, A j v = false →
        w.view v (r j) (h v + 1) = w.view v (r j) (h v + 2)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let eStar : E := w.edge v₀ (h v₀)
  have heStar : eStar ∈ P := (hp v₀ (h v₀)).mpr rfl
  let b : V → Bool := fun v => (w.port.symm (v, h v)).2
  let a : Bool → V := fun z => (w.port (eStar, !z)).1
  let target : Bool → V → Bool := fun z v =>
    (b v ^^ z) ^^ (w.flip (v, h v + 1) ^^ w.flip (v, h v + 2))
  choose r₀ hr₀e _ hr₀v using fun z => w.solve_bits hc eStar eStar (a z) (target z)
  obtain ⟨K, _, _, c, hce, hcv, hcf⟩ := w.fair_cycles hc eStar
  let r : Bool × K → E → Bool := fun j e => r₀ j.1 e ^^ c j.2 e
  let A : Bool × K → V → Bool := fun j v => (b v ^^ j.1) ^^ r j (w.edge v (h v))
  refine ⟨Bool × K, inferInstance, inferInstance, A, r, ?_, ?_, ?_⟩
  · intro j e he
    have h0 := port_symm_matching w P h hp e he false
    have h1 := port_symm_matching w P h hp e he true
    have hb0 : b (w.ends e).1 = false := by
      simpa [b, Wiring.ends] using congrArg Prod.snd h0
    have hb1 : b (w.ends e).2 = true := by
      simpa [b, Wiring.ends] using congrArg Prod.snd h1
    have he0 : w.edge (w.ends e).1 (h (w.ends e).1) = e := by
      simpa [Wiring.edge, Wiring.ends] using congrArg Prod.fst h0
    have he1 : w.edge (w.ends e).2 (h (w.ends e).2) = e := by
      simpa [Wiring.edge, Wiring.ends] using congrArg Prod.fst h1
    simp only [A, hb0, hb1, he0, he1]
    cases j.1 <;> cases r j e <;> decide
  · intro v
    have hsplit : (univ.filter fun j : Bool × K => A j v = true).card =
        (univ.filter fun k : K => A (true, k) v = true).card +
        (univ.filter fun k : K => A (false, k) v = true).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hsplit, Fintype.card_prod, Fintype.card_bool]
    by_cases hpe : w.edge v (h v) = eStar
    · have hA : ∀ z k, A (z, k) v = (b v ^^ z) := by
        intro z k
        simp [A, r, hpe, hr₀e z, hce k]
      simp only [hA]
      cases b v
      · simp
      · simp
    · have hhalf : ∀ z : Bool,
          2 * (univ.filter fun k : K => A (z, k) v = true).card = Fintype.card K := by
        intro z
        have hrew : ∀ k : K, A (z, k) v =
            (((b v ^^ z) ^^ r₀ z (w.edge v (h v))) ^^ c k (w.edge v (h v))) := by
          intro k
          simp [A, r, Bool.xor_assoc]
        simp only [hrew]
        exact card_xor_const (fun k => c k (w.edge v (h v)))
          ((b v ^^ z) ^^ r₀ z (w.edge v (h v))) (hcf (w.edge v (h v)) hpe)
      have hT := hhalf true
      have hF := hhalf false
      omega
  · intro j v hAv
    have hvne : v ≠ a j.1 := by
      intro hveq
      subst hveq
      have hpa := port_symm_matching w P h hp eStar heStar (!j.1)
      have hba : b (a j.1) = !j.1 := by
        simpa [b, a] using congrArg Prod.snd hpa
      have hea : w.edge (a j.1) (h (a j.1)) = eStar := by
        simpa [Wiring.edge, a] using congrArg Prod.fst hpa
      have htrue : A j (a j.1) = true := by
        simp only [A, r, hba, hea, hr₀e j.1, hce j.2]
        cases j.1 <;> rfl
      rw [htrue] at hAv
      exact Bool.noConfusion hAv
    have hsum : ((r j (w.edge v 0) ^^ r j (w.edge v 1)) ^^ r j (w.edge v 2)) =
        target j.1 v := by
      change (((r₀ j.1 (w.edge v 0) ^^ c j.2 (w.edge v 0)) ^^
          (r₀ j.1 (w.edge v 1) ^^ c j.2 (w.edge v 1))) ^^
          (r₀ j.1 (w.edge v 2) ^^ c j.2 (w.edge v 2))) = target j.1 v
      rw [xor_three_distrib, hr₀v j.1 v hvne, hcv j.2 v, Bool.xor_false]
    rw [xor_slots (fun i => r j (w.edge v i)) (h v)] at hsum
    exact view_eq_of_xor (b v ^^ j.1) (r j (w.edge v (h v)))
      (r j (w.edge v (h v + 1))) (r j (w.edge v (h v + 2)))
      (w.flip (v, h v + 1)) (w.flip (v, h v + 2)) hAv hsum

#print axioms Wiring.active_law

end Hexagon
