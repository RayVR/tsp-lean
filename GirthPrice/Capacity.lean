import CapacityInterval
import RepairLaw

/-!
# Integral capacity on a specified set
-/

namespace RailBridge.Uniform
open Finset
open scoped Classical
noncomputable section

/-- A supermodular demand can place all extra units on a specified set.
The largest deficit over subsets is sufficient. -/
theorem extra_capacity {E : Type} [Fintype E] [DecidableEq E] (R : Finset E → ℕ)
    (hr : ∀ P Q, R P + R Q ≤ R (P ∪ Q) + R (P ∩ Q))
    (b : E → ℕ) {S : Finset E} (hs : S.Nonempty)
    (hz : ∀ P, Disjoint P S → R P ≤ ∑ e ∈ P, b e) {d : ℕ}
    (hd : ∀ P, R P ≤ (∑ e ∈ P, b e) + d) :
    ∃ z : E → ℕ, (∑ e, z e) = d ∧ (∀ e ∉ S, z e = 0) ∧
      ∀ P : Finset E, R P ≤ (∑ e ∈ P, b e) + ∑ e ∈ P, z e := by
  let f := fun P => if P = univ then (∑ e, b e) + d else R P
  have hf (P : Finset E) : R P ≤ f P ∧ f P ≤ (∑ e ∈ P, b e) + d := by
    by_cases h : P = univ
    · simpa [f,h] using hd univ
    · simp [f,h,hd]
  have hmod (P Q : Finset E) : f P + f Q ≤ f (P ∪ Q) + f (P ∩ Q) := by
    by_cases hp : P = univ
    · simp [hp, union_eq_left.mpr (subset_univ Q)]
    by_cases hq : Q = univ
    · simp [hq, union_eq_right.mpr (subset_univ P),add_comm]
    calc
      _ = R P + R Q := by simp [f,hp,hq]
      _ ≤ _ := (hr P Q).trans (Nat.add_le_add (hf _).1 (hf _).1)
  let u (e : E) := b e + if e ∈ S then d else 0
  have hu (P : Finset E) : f P ≤ ∑ e ∈ P, u e := by
    by_cases h : Disjoint P S
    · have hn : P ≠ univ := by
        rintro rfl
        obtain ⟨e,he⟩ := hs
        exact disjoint_left.mp h (mem_univ e) he
      rw [show f P = R P by simp [f,hn]]
      exact (hz P h).trans (sum_le_sum fun e _ => Nat.le_add_right _ _)
    obtain ⟨e,he,heS⟩ := not_disjoint_iff.mp h
    simp only [u,sum_add_distrib]
    apply (hf P).2.trans
    apply Nat.add_le_add_left
    have hterm := single_le_sum (s := P) (f := fun i => if i ∈ S then d else 0)
      (fun _ _ => Nat.zero_le _) he
    simpa [heS] using hterm
  have ht (P : Finset E) : f P + (∑ e ∈ Pᶜ, b e) ≤ f univ := by
    have ht' := sum_add_sum_compl P b
    have := (hf P).2
    rw [show f univ = (∑ e, b e) + d by simp [f]]
    omega
  obtain ⟨x,hlo,hhi,hx,hx'⟩ :=
    capacity_interval f hmod b u (by intro e; simp [u]) hu ht
  let z (e : E) := x e - b e
  have hz' (P : Finset E) : (∑ e ∈ P, x e) = (∑ e ∈ P, b e) + ∑ e ∈ P, z e := by
    have h1 (e) : x e = b e + z e := (Nat.add_sub_of_le (hlo e)).symm
    rw [sum_congr rfl (fun i _ => h1 i), sum_add_distrib]
  refine ⟨z, ?_, ?_, fun P => (hf P).1.trans ((hx P).trans_eq (hz' P))⟩
  · rw [hz' univ] at hx'
    exact Nat.add_left_cancel (by simpa [f] using hx' :
      (∑ e, b e) + ∑ e, z e = (∑ e, b e) + d)
  · intro e he
    exact Nat.sub_eq_zero_of_le (by simpa [u,he] using hhi e)

#print axioms RailBridge.Uniform.extra_capacity

/-- The largest deficit is the exact number of extra repairs.
No extra repair outside S is necessary if the subsets outside S satisfy the original limits. -/
theorem repair_excess_iff {V E I : Type} [Fintype I] [Fintype E] [DecidableEq E]
    {g : I → E → V × V} (hall : ∀ i, Connected (g i) univ) (X : I → Finset E)
    (b : E → ℕ) (S : Finset E) (d : ℕ) :
    ((∀ P : Finset E, Disjoint P S → (∑ i, repairRank (g i) (X i) P) ≤ ∑ e ∈ P, b e) ∧
      ∀ P : Finset E, (∑ i, repairRank (g i) (X i) P) ≤ (∑ e ∈ P, b e) + d) ↔
    ∃ F : I → Finset E, (∀ i, Connected (g i) (X i ∪ F i)) ∧
      (∀ e ∉ S, copies F e ≤ b e) ∧ (∑ e, (copies F e - b e)) ≤ d := by
  constructor
  · rintro ⟨h0,hd⟩
    let R := fun P => ∑ i, repairRank (g i) (X i) P
    have hmod (P Q) : R P + R Q ≤ R (P ∪ Q) + R (P ∩ Q) := by
      simp only [R,← sum_add_distrib]
      exact sum_le_sum fun i _ => repairRank_supermodular (hall i) _ _ _
    have hex : ∃ z : E → ℕ, (∑ e, z e) ≤ d ∧ (∀ e ∉ S, z e = 0) ∧
        ∀ P : Finset E, R P ≤ (∑ e ∈ P, b e) + ∑ e ∈ P, z e := by
      by_cases hs : S.Nonempty
      · obtain ⟨z,hz,hout,h⟩ := extra_capacity R hmod b hs h0 hd
        exact ⟨z,hz.le,hout,h⟩
      rw [not_nonempty_iff_eq_empty] at hs
      exact ⟨fun _ => 0, by simp, fun _ _ => rfl, fun P => by simpa using h0 P (by simp [hs])⟩
    obtain ⟨z,hz,hout,hfit⟩ := hex
    obtain ⟨F,hF,hb⟩ := repair_pack (b := fun e => b e + z e) (S := X) hall
      (fun P => by rw [sum_add_distrib]; exact hfit P)
    have h (e) : copies F e ≤ b e + z e := hb e
    refine ⟨F,hF,fun e he => by simpa [hout e he] using h e, ?_⟩
    exact le_trans (sum_le_sum (fun e _ => by have := h e; omega)) hz
  · rintro ⟨F,hF,hout,hd⟩
    have h (P : Finset E) : (∑ i, repairRank (g i) (X i) P) ≤ ∑ e ∈ P, copies F e := by
      rw [copies_sum]
      exact sum_le_sum fun i _ => repair_rank_le (hall i) (hF i) P
    constructor
    · exact fun P hp => (h P).trans (sum_le_sum fun e he => hout e (disjoint_left.mp hp he))
    intro P
    calc
      _ ≤ ∑ e ∈ P, copies F e := h P
      _ ≤ ∑ e ∈ P, (b e + (copies F e - b e)) := sum_le_sum fun e _ => by omega
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add le_rfl ((sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hd)

#print axioms RailBridge.Uniform.repair_excess_iff

end
end RailBridge.Uniform
