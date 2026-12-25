import OppositeProjections
import IntegralLoads

/-!
# One price test for the mean of the opposite projections

The price can choose both the single edges and their connectors. The rank
test uses a single list of rows. Neither test fixes the frequencies of the
single edges in advance.
-/

namespace RailBridge

open Finset

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}

/-- The minimum connector price can be taken before the choice of the list.
This test applies to any specified class of allowed single edge sets. -/
theorem single_price_iff (hall : Connected g univ) (allowed : Finset E → Prop) :
    (∀ w : E → ℝ, (∀ e, 0 ≤ w e) → ∃ A, allowed A ∧
      (∑ e ∈ A, w e) + 2 * fee g w A ≤ 2/3 * ∑ e, w e) ↔
    ∃ (k : ℕ) (_ : 0 < k) (S : Fin (3*k) → Finset E), (∀ j, allowed (S j)) ∧
      (∀ e, copies S e ≤ 2*k) ∧
      ∀ P, (∑ j, repairRank g (S j) P) ≤ ∑ e ∈ P, (2*k - copies S e) / 2 := by
  classical
  constructor
  · intro h
    let C := {a : Finset E × Finset E // allowed a.1 ∧ Connected g (a.1 ∪ a.2)}
    let L : C → E → ℕ := fun a e =>
      (if e ∈ a.val.1 then 1 else 0) + 2 * (if e ∈ a.val.2 then 1 else 0)
    have htest (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
        ∃ a, (∑ e, (L a e : ℝ) * w e) ≤ ∑ e, (2 : ℝ) / 3 * w e := by
      obtain ⟨A,hA,hc⟩ := h w hw
      obtain ⟨B,hB,hfee⟩ := fee_attained (X := A) (w := w) hall
      refine ⟨⟨(A,B),hA,hB⟩,?_⟩
      rw [hfee] at hc
      simpa only [L,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ite,Nat.cast_one,
        Nat.cast_zero,add_mul,mul_assoc,ite_mul,zero_mul,one_mul,sum_add_distrib,← mul_sum,
        sum_ite_mem,univ_inter] using hc
    obtain ⟨k,hk,f,hf⟩ := uniform_load 3 (by decide) L (fun _ => 2) fun w hw => by
      simpa only [Nat.cast_ofNat] using htest w hw
    refine ⟨k,hk,fun j => (f j).val.1,fun j => (f j).property.1,?_⟩
    apply (repair_iff (b := fun _ => 2*k) hall).mpr
    refine ⟨fun j => (f j).val.2,fun j => (f j).property.2,fun e => ?_⟩
    simpa only [copies,L,sum_add_distrib,← mul_sum,mul_comm k 2] using hf e
  rintro ⟨k,hk,S,hs,hb,hr⟩ w hw
  obtain ⟨F,hF,hc⟩ := (repair_iff (b := fun _ => 2*k) hall).mp ⟨hb,hr⟩
  have hle : (∑ j, ((∑ e ∈ S j, w e) + 2 * ∑ e ∈ F j, w e)) ≤
      ∑ _j : Fin (3*k), 2/3 * ∑ e, w e := by
    rw [sum_add_distrib,← mul_sum,copies_price,copies_price,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
      show (3 : ℝ) * k * (2/3 * ∑ e, w e) = 2*k * ∑ e, w e by ring,
      mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc e) (hw e)
  haveI : Nonempty (Fin (3*k)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty hle
  exact ⟨S j,hs j,le_trans (by gcongr; exact fee_le hall (hF j)) hj⟩

namespace Subdivision.Triangles

open FractionalCuts

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {R : Equiv.Perm (I × Bool)}
    {r : City I (n+2)} {x : City I (n+2) → City I (n+2) → ℝ}

/-- For each nonnegative price table, choose an admissible deletion that
saves one third of the total after payment for double connections. -/
theorem opposite_of_prices (hn : 2 ≤ n) (hR : ∀ p, p.1 ≠ (R p).1)
    (hx : SubtourFeasible x) (hv : Value r R x)
    (hall : Connected (fun p => (p.1,(R p).1)) univ)
    (h : ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) → ∃ A, LineCore.CapComplement R A ∧
      (∑ p ∈ A, w p) + 2 * fee (fun p => (p.1,(R p).1)) w A ≤ 2/3 * ∑ p, w p)
    (a : City I (n+2)) :
    oppositeMean R n ∈ convexHull ℝ (TourHull.points a) := by
  obtain ⟨k,hk,S,hs,hb,hr⟩ := (single_price_iff hall (LineCore.CapComplement R)).mp h
  obtain ⟨T,hc,ht⟩ := (repair_iff (b := fun _ => 2*k) hall).mp ⟨hb,hr⟩
  exact opposite_of_ports (Fintype.card_fin _) hk hn hR hx hv hs hc ht a

#print axioms opposite_of_prices
#print axioms single_price_iff

end Subdivision.Triangles

end RailBridge
