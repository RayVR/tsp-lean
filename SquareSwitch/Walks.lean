import SquareSwitch.Law

/-!
# Connected rows with four spare edges

Take the complementary pairs with one common capacity vector.
All turns keep their exact counts after the integral repairs.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable (s : Switches g I) [Fintype V] [Nonempty V] [Fintype I]

/-- One list for every turn with prescribed individual capacities for the repairs. -/
theorem walks (hg : Quartic g) (hw : s.WideRows) (q : ℕ) (c : E → ℕ)
    (h : ∀ P : Finset E, q * Fintype.card (Finset I) * (P.card - 4) ≤ 2 * (∑ e ∈ P, c e)) :
    let m := q * Fintype.card (Finset I)
    ∃ f : Fin (3*(2*m)) → E → ℕ,
      (∀ i v, Even (∑ e ∈ star g v, f i e)) ∧
      (∀ i, Connected g (univ.filter fun e => 0 < f i e)) ∧
      (∀ i e, f i e ≤ 2) ∧ (∀ e, (∑ i, f i e) ≤ 3*m + 2*c e) ∧
      ∀ v a b, a ∈ star g v → b ∈ star g v → a ≠ b →
        (univ.filter fun i => Odd (f i a + f i b)).card = 2*(2*m) := by
  intro m
  let J := Fin q × Fin 3 × Finset I
  let T (i : J × Bool) := color (s.sample q i.1) i.2
  have hJ : Fintype.card J = 3*m := by
    simp only [J,Fintype.card_prod,Fintype.card_fin,m]
    ring
  have hc := connected_of_four_cuts hg.cuts
  have hb (P : Finset E) : (∑ i, repairRank g (T i) P) ≤ ∑ e ∈ P, c e := by
    rw [Fintype.sum_prod_type]
    exact le_of_mul_le_mul_left ((s.budget hg hw q P).trans (h P)) (by decide : 0 < 2)
  obtain ⟨F,hF,hc'⟩ := repair_pack (S := T) (b := c)
    (g := fun _ => g) (fun _ => hc) hb
  let t : Fin (3*(2*m)) ≃ J × Bool := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_prod,hJ,Fintype.card_bool]; ring)
  obtain ⟨f,he,hn,hu,hb,ha⟩ := assemble_pairs hg t (s.sample_parity q) hF
  refine ⟨f,he,hn,hu,fun e => (hb e).trans ?_,?_⟩
  · rw [hJ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hc' _)) _
  intro v a b ha' hb' hne
  rw [ha,s.quota q ha' hb' hne]

/-- On four specified edges, the mean use is at most one half.
On every other edge, the mean use is at most two thirds. -/
theorem spare (hg : Quartic g) (hw : s.WideRows) (Z : Finset E) (hz : Z.card ≤ 4) :
    let n := Fintype.card (Finset I)
    ∃ f : Fin (3*(4*n)) → E → ℕ,
      (∀ i v, Even (∑ e ∈ star g v, f i e)) ∧
      (∀ i, Connected g (univ.filter fun e => 0 < f i e)) ∧
      (∀ i e, f i e ≤ 2) ∧ (∀ e, (∑ i, f i e) ≤ if e ∈ Z then 6*n else 8*n) ∧
      ∀ v a b, a ∈ star g v → b ∈ star g v → a ≠ b →
        (univ.filter fun i => Odd (f i a + f i b)).card = 2*(4*n) := by
  intro n
  let c (e) := if e ∈ Z then 0 else n
  have hu (P : Finset E) : 2 * Fintype.card (Finset I) * (P.card - 4) ≤ 2 * (∑ e ∈ P, c e) := by
    have h : (∑ e ∈ P, c e) = (P \ Z).card * n := by
      rw [show P \ Z = P.filter fun e => e ∉ Z by ext; simp,← smul_eq_mul,← sum_const,sum_filter]
      simp [c]
    rw [h,mul_assoc,mul_comm _ n]
    have hp : P.card - 4 ≤ (P \ Z).card := by
      have := card_sdiff_add_card_inter P Z
      have := card_le_card (inter_subset_right : P ∩ Z ⊆ Z)
      omega
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left n hp)
  have hh := s.walks hg hw 2 c hu
  dsimp only at hh
  rw [show 2 * (2 * Fintype.card (Finset I)) = 4*n from by unfold n; omega] at hh
  obtain ⟨f,he,hc,hm,hb,ht⟩ := hh
  refine ⟨f,he,hc,hm,fun e => (hb e).trans ?_,ht⟩
  by_cases h : e ∈ Z <;> simp [c,n,h] <;> omega

#print axioms walks
#print axioms spare

end Switches

end
end RailBridge.SquareSwitch
