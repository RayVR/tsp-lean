import CapWordQuotient

/-!
# Integral connections for two short words

Use the four choices for each change row once. The integral repair
theorem assigns connectors directly to these rows.
-/

namespace RailBridge.CapWord

open Finset
noncomputable section

variable {V I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {U : Word I V} {W : Word J V} {X : L → I → Bool} {Y : L → J → Bool}

def selected (X : L → I → Bool) (Y : L → J → Bool) (r : L × Bool × Bool) :
    Finset (I ⊕ J) :=
  univ.filter fun e => Sum.elim (fun i => decide (X r.1 i = r.2.1))
    (fun j => decide (Y r.1 j = r.2.2)) e = true

theorem selected_count [DecidableEq I] [DecidableEq J] (X : L → I → Bool) (Y : L → J → Bool) (e : I ⊕ J) :
    ∑ r, (if e ∈ selected X Y r then 1 else 0 : ℕ) = 2 * Fintype.card L := by
  rw [Fintype.sum_prod_type]
  have he (a : L) : ∑ p : Bool × Bool, (if e ∈ selected X Y (a,p) then 1 else 0 : ℕ) = 2 := by
    rw [Fintype.sum_prod_type]
    cases e with
    | inl i => cases h : X a i <;> simp [Fintype.sum_bool,selected,h]
    | inr j => cases h : Y a j <;> simp [Fintype.sum_bool,selected,h]
  simp_rw [he]
  simp [Nat.mul_comm]

variable [DecidableEq I] [DecidableEq J] [Fintype V] [DecidableEq V]
    [Nonempty I] [Nonempty J] [Nonempty V]

/-- For 3k change rows, each side connects at most k of the 12k choices. -/
theorem connectors {k : ℕ} (hk : Fintype.card L = 3*k)
    (hc : Cuts U W) (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (h : Rates U X) (h' : Rates W Y)
    (hb : ∀ r p, boundary U (X r) p = boundary W (Y r) p) :
    ∃ F : L × Bool × Bool → Finset (I ⊕ J),
      (∀ r, Connected (ends U W) (selected X Y r ∪ F r)) ∧
      ∀ e, copies F e ≤ k := by
  apply (repair_counts_iff (g := fun _ => ends U W) (S := selected X Y)
    (b := fun _ => k) (fun _ => hc.connected)).mp
  intro P g hg
  have he (r) : Respects U W (X r) (Y r) (fun b c => g (r,b,c)) := by
    intro b c
    constructor
    · intro i hi
      exact hg (r,b,c) (.inl i) (.inl (by simp [selected,hi]))
    intro j hj
    exact hg (r,b,c) (.inr j) (.inl (by simp [selected,hj]))
  have hp := paid_deficit hc hs ht h h' hb P g he (fun e hP r => hg r e (.inr hP))
  rw [hk, mul_left_comm P.card] at hp
  simpa only [sum_const, smul_eq_mul, deficit] using Nat.le_of_mul_le_mul_left hp (by decide)

/-- A side has six uses per unit of k before repair and at most eight after repair. -/
theorem connected_choices {k : ℕ} (hk : Fintype.card L = 3*k)
    (hc : Cuts U W) (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (h : Rates U X) (h' : Rates W Y)
    (hb : ∀ r p, boundary U (X r) p = boundary W (Y r) p) :
    ∃ F : L × Bool × Bool → Finset (I ⊕ J),
      (∀ r, Connected (ends U W) (selected X Y r ∪ F r)) ∧
      ∀ e, (∑ r, ((if e ∈ selected X Y r then 1 else 0) +
        2 * (if e ∈ F r then 1 else 0))) ≤ 8*k := by
  obtain ⟨F,hF,he⟩ := connectors hk hc hs ht h h' hb
  refine ⟨F,hF,fun e => ?_⟩
  rw [sum_add_distrib, selected_count, hk, ← mul_sum]
  have hl := he e
  unfold copies at hl
  omega

#print axioms connected_choices

end
end RailBridge.CapWord
