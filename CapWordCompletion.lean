import CapWordQuotient
import IntegralLoads

/-!
# A finite list of connected choices for two short words

Each change row has four choices of sides. Repeat the entire list a
positive number of times. Double the connectors in each copy.
The mean side multiplicity is at most two thirds.
-/

namespace RailBridge.CapWord

open Finset
noncomputable section
local notation "𝔽" => ZMod 2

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

omit [DecidableEq I] [DecidableEq J] in
theorem partitions (hc : Cuts U W) (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (h : Rates U X) (h' : Rates W Y)
    (hb : ∀ r p, boundary U (X r) p = boundary W (Y r) p) :
    PartitionBounds (fun _ => ends U W) (selected X Y) (fun _ => 1)
      (fun _ => (Fintype.card L : ℝ) / 3) := by
  intro P g hg
  have he (r) : Respects U W (X r) (Y r) (fun b c => g (r,b,c)) := by
    intro b c
    constructor
    · intro i hi
      exact hg (r,b,c) (.inl i) (.inl (by simp [selected,hi]))
    intro j hj
    exact hg (r,b,c) (.inr j) (.inl (by simp [selected,hj]))
  have hp := paid_deficit hc hs ht h h' hb P g he (fun e hP r => hg r e (.inr hP))
  have hr : (3 : ℝ) * (∑ r, (deficit (g r) : ℝ)) ≤ P.card * (Fintype.card L : ℝ) := by
    exact_mod_cast hp
  simpa only [deficit,one_mul,sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀
    (by norm_num : (0 : ℝ) < 3),mul_comm (3 : ℝ)] using hr

/-- The whole list repeats 3k times. Each side has at most k times
the number of change rows as its total count of double connections. -/
theorem connectors (hc : Cuts U W) (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (h : Rates U X) (h' : Rates W Y)
    (hb : ∀ r p, boundary U (X r) p = boundary W (Y r) p) :
    ∃ k : ℕ, 0 < k ∧ ∃ F : Fin (3*k) → L × Bool × Bool → Finset (I ⊕ J),
      (∀ a r, Connected (ends U W) (selected X Y r ∪ F a r)) ∧
      ∀ e, (∑ a, ∑ r, if e ∈ F a r then 1 else 0) ≤ k * Fintype.card L := by
  classical
  let C := {F : L × Bool × Bool → Finset (I ⊕ J) //
    ∀ r, Connected (ends U W) (selected X Y r ∪ F r)}
  let load (F : C) (e : I ⊕ J) : ℕ := ∑ r, if e ∈ F.val r then 1 else 0
  have hl (F : C) (e) : (load F e : ℝ) = Use (fun _ => 1) F.val e := by
    unfold load Use
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  obtain ⟨k,hk,f,hf⟩ := uniform_load 3 (by decide) load (fun _ => Fintype.card L) (by
    intro w hw
    obtain ⟨F,hF,hwF⟩ := joint_fee (fun _ => hc.connected) (fun _ => zero_le_one)
      (partitions hc hs ht h h' hb) w hw
    refine ⟨⟨F,hF⟩,?_⟩
    simp_rw [hl]
    rw [use_price]
    simpa only [Nat.cast_ofNat] using hwF)
  exact ⟨k,hk,fun a => (f a).val,fun a => (f a).property,hf⟩

/-- A common list of connected rows has total load at most two thirds
on each side. The additions do not change any degree parity. -/
theorem connected_choices (hc : Cuts U W) (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (h : Rates U X) (h' : Rates W Y)
    (hb : ∀ r p, boundary U (X r) p = boundary W (Y r) p) :
    ∃ k : ℕ, 0 < k ∧ ∃ F : Fin (3*k) → L × Bool × Bool → Finset (I ⊕ J),
      (∀ a r, Connected (ends U W) (selected X Y r ∪ F a r)) ∧
      ∀ e, (∑ a, ∑ r, ((if e ∈ selected X Y r then 1 else 0) +
        2 * (if e ∈ F a r then 1 else 0))) ≤ 8 * (k * Fintype.card L) := by
  obtain ⟨k,hk,F,hF,he⟩ := connectors hc hs ht h h' hb
  refine ⟨k,hk,F,hF,fun e => ?_⟩
  simp only [sum_add_distrib,← mul_sum,selected_count,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul]
  have := he e
  nlinarith

#print axioms connected_choices

end
end RailBridge.CapWord
