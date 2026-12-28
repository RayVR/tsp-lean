import SquareSwitch.Hull
import SquareSwitch.Atom
import SignedLoads

/-!
# A neighborhood of the fair point on a quartic atom

The partition inequality has one unit of slack for each nonconstant
label map. The total deviation from one half can be as large as one.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable {s : Switches g I} {A B : Finset I} {i : I} {e : E}

variable [Fintype V] [Nonempty V] {f : V → V}

private theorem slack (hg : Quartic g) (hq : ∀ i, s.Square i)
    (hw : Width g 8 (s.row A))
    (hf : ∀ e ∈ s.row A, f (g e).1 = f (g e).2)
    (hn : 1 < (univ.image f).card) :
    2 * (univ.image f).card ≤ (s.contacts f).card := by
  have hc := connected_of_four_cuts hg.cuts
  have hle : (univ.image f).card - 1 ≤ repairRank g (s.row A) (changes g f) := by
    refine labels_le_repair_rank hc f fun e he => he.elim (hf e) ?_
    exact fun h => by simpa [changes] using h
  obtain ⟨l,hl⟩ := labels hc (s.row A) (changes g f)
  have h := (hl.bound (eight_wide hw)).trans
    (sum_le_sum_of_subset (show changes g f \ s.row A ⊆ changes g f from sdiff_subset))
  rw [sum_const,smul_eq_mul,contact_count hg hq hf,count,if_neg (by omega)] at h
  omega

variable [Fintype I] {x : I → ℝ}

theorem pay_bias (hg : Quartic g) (hq : ∀ i, s.Square i)
    (hw : ∀ A, Width g 8 (s.row A)) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hb : (∑ i, |x i - 1/2|) ≤ 1) : s.Pay x := by
  intro A f hf
  by_cases hn : 1 < (univ.image f).card
  · have h := slack hg hq (hw A) hf hn
    have h₁ : 2 * ((univ.image f).card : ℝ) ≤ (s.contacts f).card := by exact_mod_cast h
    have h₂ : ∑ i ∈ s.contacts f, |x i - 1/2| ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans hb
    have h₃ (i : I) : 1/2 ≤ changeProb A x i + |x i - 1/2| := by
      unfold changeProb
      split <;> linarith [le_abs_self (x i - 1/2),neg_le_abs (x i - 1/2)]
    have h₄ := sum_le_sum (s := s.contacts f) fun i _ => h₃ i
    rw [sum_const,nsmul_eq_mul,sum_add_distrib] at h₄
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
  refine sum_nonneg fun i _ => ?_
  unfold changeProb
  split
  · exact sub_nonneg.mpr (hx i).2
  exact (hx i).1

/-- The switch polytope contains the intersection of the unit cube
and the closed one-norm ball of radius one about the fair point. -/
theorem atom_bias (hg : Quartic g) (hq : ∀ i, s.Square i)
    (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h₆ : SixCuts g) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hb : (∑ i, |x i - 1/2|) ≤ 1) :
    x ∈ convexHull ℝ s.choices :=
  (switch_hull hg hq).mpr ⟨hx,pay_bias hg hq (s.mixed_width hq hn hl hg h₆) hx hb⟩

/-- Integer targets give a single finite list with the specified
number of occurrences of the second matching. -/
theorem counts (hg : Quartic g) (hq : ∀ i, s.Square i)
    (d : ℕ) (hd : 0 < d) (b : I → ℕ)
    (hx : ∀ i, (b i : ℝ) / d ∈ Set.Icc (0:ℝ) 1)
    (hp : s.Pay (fun i => (b i : ℝ) / d)) :
    ∃ q : ℕ, 0 < q ∧ ∃ B : Fin (d*q) → Finset I,
      (∀ j, Connected g (s.row (B j))) ∧
      ∀ i, (univ.filter fun j => i ∈ B j).card = q * b i := by
  classical
  let J := {B : Finset I // Connected g (s.row B)}
  let L (B : J) (i : I) : ℕ := if i ∈ B.val then 1 else 0
  obtain ⟨q,hq',B,hB⟩ := signed_load d hd L b (by
    intro w
    obtain ⟨B,hB,hcost⟩ := signed hg hq hp hx w
    refine ⟨⟨B,hB⟩,?_⟩
    simpa [L,bitVec] using hcost)
  refine ⟨q,hq',fun j => (B j).val,fun j => (B j).property,fun i => ?_⟩
  rw [card_filter]
  exact hB i

#print axioms atom_bias
#print axioms counts

end Switches

end
end RailBridge.SquareSwitch
