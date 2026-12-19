import CubicSolveBits

/-!
# Fair cycles on cubic slots

The finite set contains all even edge assignments with `false` on one fixed edge.
On each other edge, this set gives an equal count for the two bit values.
-/

namespace Hexagon

open Finset RailBridge

theorem xor_three_distrib (a b c d e f : Bool) :
    (((a ^^ d) ^^ (b ^^ e)) ^^ (c ^^ f)) = (((a ^^ b) ^^ c) ^^ ((d ^^ e) ^^ f)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private lemma even_toNat_three_iff (a b c : Bool) :
    Even (a.toNat + b.toNat + c.toNat) ↔ ((a ^^ b) ^^ c) = false := by
  cases a <;> cases b <;> cases c <;> decide

private lemma parity_at_root {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (w : Wiring V E) (r : E → Bool) (a : V)
    (h : ∀ v, v ≠ a → ((r (w.edge v 0) ^^ r (w.edge v 1)) ^^ r (w.edge v 2)) = false) :
    ((r (w.edge a 0) ^^ r (w.edge a 1)) ^^ r (w.edge a 2)) = false := by
  have hsum : (∑ v : V, ∑ i : Slot, (r (w.edge v i)).toNat) = 2 * ∑ f : E, (r f).toNat := by
    rw [w.slot_sum (fun v i => (r (w.edge v i)).toNat)]
    simp only [w.port_edge, Fintype.sum_bool, ← two_mul, ← mul_sum]
  have hev_all : Even (∑ v : V, ∑ i : Slot, (r (w.edge v i)).toNat) := by
    rw [hsum]
    exact even_two_mul _
  have hsplit : (∑ i : Slot, (r (w.edge a i)).toNat) +
      ∑ v ∈ univ.erase a, ∑ i : Slot, (r (w.edge v i)).toNat =
      ∑ v : V, ∑ i : Slot, (r (w.edge v i)).toNat :=
    add_sum_erase univ (fun v => ∑ i : Slot, (r (w.edge v i)).toNat) (mem_univ a)
  have hev_rest : Even (∑ v ∈ univ.erase a, ∑ i : Slot, (r (w.edge v i)).toNat) := by
    refine sum_induction (fun v => ∑ i : Slot, (r (w.edge v i)).toNat)
      Even (fun _ _ => Even.add) Even.zero fun v hv => ?_
    dsimp only
    rw [Fin.sum_univ_three, even_toNat_three_iff]
    exact h v (mem_erase.mp hv).1
  have hev_a : Even (∑ i : Slot, (r (w.edge a i)).toNat) := by
    rw [← hsplit] at hev_all
    exact (Nat.even_add.mp hev_all).mpr hev_rest
  rw [Fin.sum_univ_three, even_toNat_three_iff] at hev_a
  exact hev_a

theorem Wiring.fair_cycles {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Nonempty V]
    (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    (e : E) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (r : J → E → Bool),
      (∀ j, r j e = false) ∧
      (∀ j v, ((r j (w.edge v 0) ^^ r j (w.edge v 1)) ^^ r j (w.edge v 2)) = false) ∧
      (∀ f, f ≠ e → 2 * (univ.filter fun j => r j f = true).card = Fintype.card J) := by
  let J := { r : E → Bool // r e = false ∧
    ∀ v, ((r (w.edge v 0) ^^ r (w.edge v 1)) ^^ r (w.edge v 2)) = false }
  have hne : Nonempty J := ⟨⟨fun _ => false, rfl, fun _ => rfl⟩⟩
  refine ⟨J, inferInstance, hne, Subtype.val, fun j => j.2.1, fun j => j.2.2, ?_⟩
  intro f hfe
  obtain ⟨a⟩ := ‹Nonempty V›
  let s : E → Bool := fun x => decide (x = f)
  let b : V → Bool := fun v => ((s (w.edge v 0) ^^ s (w.edge v 1)) ^^ s (w.edge v 2))
  obtain ⟨r1, hr1e, hr1f, hr1v⟩ := w.solve_bits hc e f a b
  let r0 : E → Bool := fun x => r1 x ^^ s x
  have hr0e : r0 e = false := by
    simp [r0, s, hr1e, hfe.symm]
  have hr0f : r0 f = true := by
    simp [r0, s, hr1f]
  have hr0v : ∀ v, v ≠ a →
      ((r0 (w.edge v 0) ^^ r0 (w.edge v 1)) ^^ r0 (w.edge v 2)) = false := by
    intro v hva
    simp only [r0]
    rw [xor_three_distrib, hr1v v hva]
    exact Bool.xor_self (b v)
  have hr0all : ∀ v, ((r0 (w.edge v 0) ^^ r0 (w.edge v 1)) ^^ r0 (w.edge v 2)) = false := by
    intro v
    by_cases hva : v = a
    · subst hva
      exact parity_at_root w r0 v hr0v
    · exact hr0v v hva
  let τ : J → J := fun j =>
    ⟨fun x => j.1 x ^^ r0 x,
      by simp [j.2.1, hr0e],
      fun v => by
        rw [xor_three_distrib, j.2.2 v, hr0all v]
        rfl⟩
  have hτ : Function.Involutive τ := fun j => by
    apply Subtype.ext
    funext x
    simp [τ, Bool.xor_assoc]
  have hsym : (∑ j : J, if j.1 f = true then 1 else 0) =
      ∑ j : J, if (τ j).1 f = true then 1 else 0 :=
    (Equiv.sum_comp (hτ.toPerm τ) (fun j : J => if j.1 f = true then 1 else 0)).symm
  calc
    2 * (univ.filter fun j : J => j.1 f = true).card
        = 2 * ∑ j : J, if j.1 f = true then 1 else 0 := by rw [card_filter]
    _ = (∑ j : J, if j.1 f = true then 1 else 0) +
        ∑ j : J, if (τ j).1 f = true then 1 else 0 := by rw [two_mul, ← hsym]
    _ = ∑ j : J, ((if j.1 f = true then 1 else 0) +
        (if (τ j).1 f = true then 1 else 0)) := sum_add_distrib.symm
    _ = ∑ _j : J, 1 := by
          refine sum_congr rfl fun j _ => ?_
          have htf : (τ j).1 f = !(j.1 f) := by simp [τ, hr0f]
          rw [htf]
          cases j.1 f <;> rfl
    _ = Fintype.card J := by simp

#print axioms Wiring.fair_cycles

end Hexagon
