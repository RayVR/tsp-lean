import PortQuotas
import IntegralLoads

/-!
# Signed prices for port parity

A signed price at a label tests equality of the odd incidence quota.
An edge has a nonnegative price because its budget is an upper bound.
-/

namespace RailBridge.Subdivision.LineCore

open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {M : ℕ} {R : Perm (I × Bool)}

/-- Test a single row for each price table. The port prices can have either sign. -/
def PortPrices (R : Perm (I × Bool)) (M : ℕ) : Prop :=
  ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) → ∀ z : I → ℝ,
    ∃ a : I × Bool → ℕ, (∀ i, Even (∑ e ∈ incident R i, a e)) ∧
      Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < a p) ∧
      (∀ p, a p ≤ M) ∧
      (∑ p, (a p : ℝ) * w p) + (∑ i, (portBit R a (i,false) : ℝ) * z i) ≤
        2/3 * ((∑ p, w p) + ∑ i, z i)

theorem prices_of_exact_ports {k : ℕ} {f : Fin (3*k) → I × Bool → ℕ}
    (hk : 0 < k) (h : SplitRows R M f) (ht : ∀ i, portTotal R f i = 2*k) :
    PortPrices R M := by
  intro w hw z
  have hb : (∑ j, ∑ p, (f j p : ℝ) * w p) ≤ 2*k * ∑ p, w p := by
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [← sum_mul,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.2.2.2.2 p) (hw p)
  have hv : (∑ j, ∑ i, (portBit R (f j) (i,false) : ℝ) * z i) = 2*k * ∑ i, z i := by
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul,← Nat.cast_sum,← portTotal,ht]
    push_cast
    rfl
  have hl : (∑ j, ((∑ p, (f j p : ℝ) * w p) +
      ∑ i, (portBit R (f j) (i,false) : ℝ) * z i)) ≤
      ∑ _j : Fin (3*k), 2/3 * ((∑ p, w p) + ∑ i, z i) := by
    rw [sum_add_distrib,hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linarith
  haveI : Nonempty (Fin (3*k)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty hl
  exact ⟨f j,h.1 j,h.2.2.1 j,h.2.2.2.1 j,hj⟩

/-- For one given rotation the prices characterize an exact law. -/
theorem exact_ports_iff_prices (hR : ∀ p, p.1 ≠ (R p).1) :
    (∃ k, 0 < k ∧ ∃ f : Fin (3*k) → I × Bool → ℕ, SplitRows R M f ∧
      ∀ i, portTotal R f i = 2*k) ↔ PortPrices R M := by
  classical
  refine ⟨fun ⟨_,hk,_,hf,ht⟩ => prices_of_exact_ports hk hf ht,?_⟩
  intro h
  let A := {a : I × Bool → Fin (M+1) //
    (∀ i, Even (∑ e ∈ incident R i, (a e : ℕ))) ∧
      Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < (a p : ℕ))}
  let E := (I × Bool) ⊕ I ⊕ I
  let L : A → E → ℕ := fun a =>
    let u i := portBit R (fun e => (a.val e : ℕ)) (i,false)
    Sum.elim (fun e => (a.val e : ℕ)) (Sum.elim u (fun i => 1-u i))
  let B : E → ℕ := Sum.elim (fun _ => 2) (Sum.elim (fun _ => 2) (fun _ => 1))
  obtain ⟨k,hk,s,hs⟩ := uniform_load 3 (by decide) L B (by
    intro c hc
    let w (p : I × Bool) := c (.inl p)
    let x (i : I) := c (.inr (.inl i))
    let y (i : I) := c (.inr (.inr i))
    obtain ⟨a,he,hc',hm,hp⟩ := h w (fun p => hc _) (fun i => x i - y i)
    let r : A := ⟨fun p => ⟨a p,Nat.lt_succ_of_le (hm p)⟩,he,hc'⟩
    refine ⟨r,?_⟩
    have hu (i) : portBit R a (i,false) ≤ 1 := by unfold portBit; omega
    simp only [E,Fintype.sum_sum_type,B,L,Sum.elim_inl,Sum.elim_inr,r,Nat.cast_sub (hu _),
      Nat.cast_one,Nat.cast_ofNat,sub_mul,one_mul,← mul_sum,sum_sub_distrib]
    simp only [mul_sub,sum_sub_distrib,w,x,y] at hp
    linarith)
  let f (j : Fin (3*k)) (p : I × Bool) := ((s j).val p : ℕ)
  have ht (i : I) : portTotal R f i = 2*k := by
    have h₁ : portTotal R f i ≤ k*2 := hs (.inr (.inl i))
    have h₂ : (∑ j, (1-portBit R (f j) (i,false))) ≤ k*1 := hs (.inr (.inr i))
    have he : portTotal R f i + (∑ j, (1-portBit R (f j) (i,false))) =
        ∑ _j : Fin (3*k), 1 := by
      rw [portTotal,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by unfold portBit; omega
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
    omega
  refine ⟨k,hk,f,⟨fun j => (s j).property.1,?_,fun j => (s j).property.2,
    fun j p => Nat.le_of_lt_succ ((s j).val p).isLt,?_⟩,ht⟩
  · intro i
    rw [← portTotal_eq hR,ht]
  intro p
  rw [mul_comm 2 k]
  exact hs (.inl p)

#print axioms exact_ports_iff_prices

end RailBridge.Subdivision.LineCore
