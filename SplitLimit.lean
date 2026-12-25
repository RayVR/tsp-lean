import IntegralLoads
import RailSplitNecessary

/-!
# Split covers from paths of equal length

Finite price separation converts arbitrarily long path budgets into one split cover.
-/

namespace RailBridge.Subdivision

open Finset RailBridge

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

/-- The limit preserves a bound on the multiplicity of each edge in each row. -/
theorem split_limit (M : ℕ)
    (h : ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ ∃ b : Fin (3 * k) → I × Bool → ℕ,
      (∀ j i, Even (∑ p ∈ LineCore.incident R i, b j p)) ∧
      (∀ j, Connected (fun p : I × Bool => (p.1,(R p).1))
        (univ.filter fun p => 0 < b j p)) ∧
      (∀ j p, b j p ≤ M) ∧ (∀ p, (∑ j, b j p) ≤ 2 * k) ∧
      ∀ i, ∃ t, n * t ≤ k ∧
        (∑ j, if Odd (∑ p ∈ LineCore.side R (i,false), b j p) then 1 else 2) ≤ 4 * k + 2 * t) :
    ∃ k : ℕ, 0 < k ∧ ∃ f : Fin (3 * k) → I × Bool → ℕ,
      (∀ j i, Even (∑ e ∈ LineCore.incident R i, f j e)) ∧ LineCore.OddQuota R f ∧
      (∀ j, Connected (fun p => (p.1, (R p).1)) (univ.filter fun p => 0 < f j p)) ∧
      (∀ j p, f j p ≤ M) ∧ (∀ p, (∑ j, f j p) ≤ 2 * k) := by
  classical
  let Good := {b : I × Bool → Fin (M+1) //
    (∀ i, Even (∑ p ∈ LineCore.incident R i, (b p : ℕ))) ∧
      Connected (fun p : I × Bool ↦ (p.1, (R p).1))
        (univ.filter fun p ↦ 0 < (b p : ℕ))}
  let E := I ⊕ (I × Bool)
  let load : Good → E → ℕ := fun b e ↦ Sum.elim
    (fun i ↦ if Odd (∑ p ∈ LineCore.side R (i, false), (b.val p : ℕ)) then 1 else 2)
    (fun p ↦ b.val p) e
  let bound : E → ℕ := Sum.elim (fun _ ↦ 4) (fun _ ↦ 2)
  have happ (n : ℕ) (hn : 0 < n) :
      ∃ q : ℕ, 0 < q ∧ ∃ f : Fin (3 * q) → Good,
        ∀ e, n * (∑ j, load (f j) e) ≤ q * (n * bound e + 2) := by
    obtain ⟨q,hq,b,he,hc,hb,hs,ht⟩ := h n hn
    let f : Fin (3 * q) → Good := fun j =>
      ⟨fun p => ⟨b j p, Nat.lt_succ_of_le (hb j p)⟩,he j,hc j⟩
    refine ⟨q,hq,f,?_⟩
    rintro (i | p)
    · obtain ⟨t,hlim,hcost⟩ := ht i
      apply (Nat.mul_le_mul_left n hcost).trans
      change n * (4 * q + 2 * t) ≤ q * (n * 4 + 2)
      linarith
    apply (Nat.mul_le_mul_left n (hs p)).trans
    change n * (2 * q) ≤ q * (n * 2 + 2)
    linarith
  obtain ⟨q,hq,f,hf⟩ := uniform_load_limit 3 (by decide) load bound 2 happ
  let cap : Fin (3 * q) → I × Bool → ℕ := fun j p ↦ f j |>.val p
  refine ⟨q, hq, cap, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i
    exact (f j).property.1 i
  · intro i
    have hload := hf (.inl i)
    have hcount :
        (∑ j, (if Odd (∑ p ∈ LineCore.side R (i, false), cap j p)
          then 1 else 2)) ≤ 4 * q := by
      simpa [load, bound, cap, mul_comm] using hload
    have hpart := parity_load (fun j => ∑ p ∈ LineCore.side R (i, false), cap j p)
    omega
  · intro j
    exact (f j).property.2
  · intro j p
    exact Nat.le_of_lt_succ ((f j).val p).isLt
  · intro p
    simpa [load, bound, cap, mul_comm] using hf (.inr p)

/-- Port budgets for all common lengths give one finite split cover. -/
theorem split_cover_of_all_lengths (hR : ∀ p, p.1 ≠ (R p).1)
    (h : ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ PortBudget (fun _ ↦ n) R k) :
    ∃ k : ℕ, 0 < k ∧ LineCore.SplitCover R k := by
  apply split_limit (R := R) 2
  intro n hn
  obtain ⟨q,hq,hp⟩ := h n hn
  exact ⟨q,hq,hp.project hR⟩

#print axioms split_cover_of_all_lengths

end

end RailBridge.Subdivision
