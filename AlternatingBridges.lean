import BridgePrices
import TwoPriceFactors

/-!
# Exact bridge criterion for alternating cap edges

If all rows take exactly one single edge per port on a single circuit,
only two single edge sets are possible. Two rank factors decide whether
the required connections fit. The factors can differ.
-/

namespace RailBridge.Subdivision.Triangles

open Finset FractionalCuts

variable {I : Type} [DecidableEq I] {R : Equiv.Perm (I × Bool)} {A : Finset (I × Bool)}

private theorem alternating_ports (h : ∀ p, p ∈ A ↔ R p ∉ A) : LineCore.CapComplement R A := by
  have hd (p) : portDegree R A p = 1 := by
    have hr := h (R.symm p)
    rw [Equiv.apply_symm_apply] at hr
    by_cases ha : p ∈ A <;> simp [portDegree,hr,ha]
  exact ⟨fun p => (hd p).ge,fun i => (hd _).trans (hd _).symm⟩

variable [Fintype I]

private theorem alternating_ne (h : ∀ p, p ∈ A ↔ R p ∉ A) (p : I × Bool) :
    A.Nonempty ∧ Aᶜ.Nonempty := by
  by_cases hp : p ∈ A
  · exact ⟨⟨p,hp⟩,R p,mem_compl.mpr ((h p).mp hp)⟩
  exact ⟨⟨R p,by simpa [h p] using hp⟩,p,mem_compl.mpr hp⟩

private theorem alternating_compl (h : ∀ p, p ∈ A ↔ R p ∉ A) :
    ∀ p, p ∈ Aᶜ ↔ R p ∉ Aᶜ := by
  intro p
  simp only [mem_compl,not_not]
  exact not_iff_comm.mp (h p).symm

private theorem alternating_choice (hs : ∀ z : I × Bool → Bool, (∀ p, z p = z (R p)) →
    ∀ p q, z p = z q) (h : ∀ p, p ∈ A ↔ R p ∉ A) (p₀ : I × Bool) (B : Finset (I × Bool)) :
    (∀ p, p ∈ B ↔ R p ∉ B) ↔ B = A ∨ B = Aᶜ := by
  classical
  constructor
  · intro hb
    let z (p) := decide (p ∈ B ↔ p ∈ A)
    have hz (p) : z p = z (R p) := by
      unfold z
      apply decide_eq_decide.mpr
      rw [hb p,h p]
      tauto
    have he (p) : (p ∈ B ↔ p ∈ A) ↔ (p₀ ∈ B ↔ p₀ ∈ A) :=
      decide_eq_decide.mp (hs z hz p p₀)
    by_cases hp : p₀ ∈ B ↔ p₀ ∈ A
    · exact .inl (Finset.ext fun p => (he p).mpr hp)
    right
    ext p
    have := he p
    rw [mem_compl]
    tauto
  rintro (rfl | rfl)
  · exact h
  exact alternating_compl h

/-- For a single circuit this test characterizes all laws with alternating
single edges. The two rows may have different frequencies and repairs. -/
theorem alternating_bridges_iff [Nonempty I]
    (hs : ∀ z : I × Bool → Bool, (∀ p, z p = z (R p)) → ∀ p q, z p = z q)
    (h : ∀ p, p ∈ A ↔ R p ∉ A) :
    let g := fun p : I × Bool => (p.1,(R p).1)
    (∃ (k : ℕ) (_ : 0 < k) (S T : Fin (3*k) → Finset (I × Bool)),
      (∀ j p, p ∈ S j ↔ R p ∉ S j) ∧ (∀ j, Connected g (S j ∪ T j)) ∧
      ∀ p, copies S p + 2 * copies T p ≤ 2*k) ↔
    ∀ P ⊆ Aᶜ, ∀ Q ⊆ A, P.card * Q.card ≤ (2 * P.card - 6 * repairRank g A P) *
      (2 * Q.card - 6 * repairRank g Aᶜ Q) := by
  classical
  intro g
  have hall : Connected g univ := fun f hf i j =>
    hs (fun p => f p.1) (fun p => hf p (mem_univ _)) (i,false) (j,false)
  let a : I × Bool := (Classical.arbitrary I,false)
  have hne := alternating_ne h a
  rw [← two_price_factors hall hne.1 hne.2,single_price_iff hall]
  constructor
  · rintro ⟨k,hk,S,T,hS,hc,ht⟩
    exact ⟨k,hk,S,fun j => (alternating_choice hs h a _).mp (hS j),
      (repair_iff (b := fun _ => 2*k) hall).mpr ⟨T,hc,ht⟩⟩
  rintro ⟨k,hk,S,hS,hb,hr⟩
  obtain ⟨T,hc,ht⟩ := (repair_iff (b := fun _ => 2*k) hall).mp ⟨hb,hr⟩
  exact ⟨k,hk,S,T,fun j => (alternating_choice hs h a _).mpr (hS j),hc,ht⟩

variable {n : ℕ} {r : City I (n+2)} {x : City I (n+2) → City I (n+2) → ℝ}

/-- The product test suffices for the mean projection even with several caps. -/
theorem opposite_of_product (hn : 2 ≤ n) (hR : ∀ p, p.1 ≠ (R p).1)
    (hx : SubtourFeasible x) (hv : Value r R x)
    (h : ∀ p, p ∈ A ↔ R p ∉ A)
    (hall : Connected (fun p => (p.1,(R p).1)) univ)
    (hr : let g := fun p : I × Bool => (p.1,(R p).1)
      ∀ P ⊆ Aᶜ, ∀ Q ⊆ A, P.card * Q.card ≤ (2 * P.card - 6 * repairRank g A P) *
        (2 * Q.card - 6 * repairRank g Aᶜ Q))
    (a : City I (n+2)) : oppositeMean R n ∈ convexHull ℝ (TourHull.points a) := by
  haveI : Nonempty I := ⟨r.1⟩
  have hne := alternating_ne h (r.1,false)
  refine opposite_of_prices hn hR hx hv hall (fun w hw => ?_) a
  obtain ⟨S,hS,hc⟩ := (two_price_factors hall hne.1 hne.2).mpr hr w hw
  refine ⟨S,alternating_ports ?_,hc⟩
  rcases hS with rfl | rfl
  · exact h
  exact alternating_compl h

/-- One connected factor leaves a budget of one quarter for the other.
Four disjoint completions suffice, regardless of the number of cycles. -/
theorem opposite_of_four (hn : 2 ≤ n) (hR : ∀ p, p.1 ≠ (R p).1)
    (hx : SubtourFeasible x) (hv : Value r R x)
    (h : ∀ p, p ∈ A ↔ R p ∉ A)
    (hc : Connected (fun p => (p.1,(R p).1)) A)
    (hr : ∀ Q ⊆ A, 4 * repairRank (fun p => (p.1,(R p).1)) Aᶜ Q ≤ Q.card)
    (a : City I (n+2)) : oppositeMean R n ∈ convexHull ℝ (TourHull.points a) := by
  have hall := connected_mono hc (subset_univ _)
  refine opposite_of_product hn hR hx hv h hall ?_ a
  intro g P _ Q hQ
  have hz : repairRank g A P = 0 :=
    (repairRank_eq_zero_iff hall _ _).mpr (connected_mono hc subset_union_left)
  have hq : Q.card ≤ 2 * (2 * Q.card - 6 * repairRank g Aᶜ Q) := by
    have := hr Q hQ
    unfold g
    omega
  rw [hz,mul_zero,Nat.sub_zero,mul_assoc,mul_left_comm]
  exact Nat.mul_le_mul_left _ hq

#print axioms alternating_bridges_iff
#print axioms opposite_of_product
#print axioms opposite_of_four

end RailBridge.Subdivision.Triangles
