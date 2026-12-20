import TwoFreeRank
import PairFold
import SplitReadout
import BlockDensity

/-!
# Rank tests on the children of a tight cut

The four root ports give a total charge of four.
Each part has an outlet of four or more.
Thus a partition into k parts has 2(k − 1) or more internal edges between parts.
The two colors have a joint rank limit of one third.
The fair choice of a color gives one sixth for each rank and one twelfth for each edge.
-/

namespace CutParityLaw

open Finset RailBridge RailBridge.Paired
open scoped Classical

variable {I B Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype B] [DecidableEq B] [Fintype Ω]

theorem rank_partition {g : B → I × I} {a : Fin 4 → I} (hreg : RegularShore g a)
    {μ : Ω → ℝ} {Y : Ω → B → Bool}
    (ho : ColorRank g μ Y) :
    PartitionBounds (fun _ : Ω × Bool => g)
      (fun x => univ.filter fun b => (Y x.1 b ^^ x.2) = true)
      (fun x => μ x.1 / 2) (fun _ => 1 / 12) := by
  have hi (w : Ω) (c : Bool) :
      (univ.filter fun b => (Y w b ^^ c) = true) = color (Y w) (!c) := by
    ext b
    cases h : Y w b <;> cases c <;> simp [color, h]
  refine RankBound.partition (t := 1/6) ?_ ?_
  · intro α _ a f hc hf
    have hh := ho a (fun i => f (i.1, !i.2))
      (fun i b hb => hc (i.1, !i.2) b (by simpa only [hi, Bool.not_not] using hb))
      (fun i => hf (i.1, !i.2))
    rw [Fintype.sum_prod_type] at hh ⊢
    refine le_trans ?_ ((div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring))
    rw [sum_div]
    refine sum_le_sum fun i _ => ?_
    simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false]
    exact le_of_eq (by ring)
  · intro P f hf
    have hh := regular_partition_bound hreg (P := P) (Sx := ∅) (f := f)
      (by simpa using hf)
    rw [sdiff_empty] at hh
    rw [sum_const, nsmul_eq_mul]
    have h' : 4 * (((univ.image f).card - 1 : ℕ) : ℝ) ≤ 2 * (P.card : ℝ) := by
      exact_mod_cast hh
    linarith

/-- An internal edge has no specified marginal before the fair choice of a color. -/
theorem rank_rule
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u)) (k : Fin 3)
    (μ : Ω → ℝ) (Y : Ω → B → Bool)
    (hμ : ∀ w, 0 ≤ μ w) (hsum : ∑ w, μ w = 1)
    (p : Ω → Fin 4 → Bool) (q : Ω → I → Fin 4 → Bool)
    (hp_even : ∀ w, Even (∑ j, (p w j).toNat))
    (hp_off : ∀ w j, j ∉ activeRoot k → p w j = false)
    (hp_bit : ∀ j ∈ activeRoot k, (∑ w, if p w j then μ w else 0) = 2 / 3)
    (hq_u : ∀ w j, q w (u j).1 (u j).2 = p w j)
    (hq_e : ∀ w b, q w (e b).1.1 (e b).1.2 = Y w b ∧ q w (e b).2.1 (e b).2.2 = Y w b)
    (hq_even : ∀ w i, Even (∑ j, (q w i j).toNat))
    (h1 : ∀ i, (∑ w, if q w i 0 ≠ q w i 1 then μ w else 0) = 2 / 3)
    (h2 : ∀ i, (∑ w, if q w i 0 ≠ q w i 2 then μ w else 0) ≤ 2 / 3)
    (h3 : ∀ i, (∑ w, if q w i 0 ≠ q w i 3 then μ w else 0) ≤ 2 / 3)
    (ho : ColorRank (lower e) μ Y) :
    HasRule u e k := by
  obtain ⟨r, t, hn, ht, hr, hout, hh, hp⟩ :=
    port_samples k μ Y hμ hsum p q hp_even hp_off hp_bit hq_u hq_e hq_even h1 h2 h3
  exact ParityRule.rule {
    nonneg := hn
    total := ht
    root := hr
    outputs := hout
    half := hh
    all_connected := regular_connected hreg
    partition := rank_partition hreg ho
    even := fun x f => pin_balance_indicator hu (r x) (t x) _ (hp x).1 (hp x).2 f }

open FractionalCuts TSPRealTours in
/-- The tests on the children of tight blocks suffice for the metric bound. -/
theorem half_of_rank_blocks {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (h : ∀ {T : Finset V} (P : Finpartition T), TightQuotient x P →
      5 ≤ Fintype.card P.parts →
      ∀ {D : Type} [Fintype D] [DecidableEq D]
        (u : Fin 4 → P.parts × Fin 4)
        (e : D → (P.parts × Fin 4) × (P.parts × Fin 4)),
        Function.Bijective (pinList u e) → Function.Injective (Prod.fst ∘ u) →
        RegularShore (lower e) (Prod.fst ∘ u) →
        (∀ f : P.parts → Bool, 2 ≤ (univ.filter fun i => f i = true).card →
          (∃ i, f i = false) → 6 ≤ outlet (lower e) (Prod.fst ∘ u) f) →
        ∀ k : Fin 3, ∃ (W : Type) (_ : Fintype W) (μ : W → ℝ) (Y : W → D → Bool)
          (p : W → Fin 4 → Bool) (q : W → P.parts → Fin 4 → Bool),
          (∀ w, 0 ≤ μ w) ∧ (∑ w, μ w = 1) ∧
          (∀ w, Even (∑ j, (p w j).toNat)) ∧
          (∀ w j, j ∉ activeRoot k → p w j = false) ∧
          (∀ j ∈ activeRoot k, (∑ w, if p w j then μ w else 0) = 2 / 3) ∧
          (∀ w j, q w (u j).1 (u j).2 = p w j) ∧
          (∀ w b, q w (e b).1.1 (e b).1.2 = Y w b ∧ q w (e b).2.1 (e b).2.2 = Y w b) ∧
          (∀ w i, Even (∑ j, (q w i j).toNat)) ∧
          (∀ i, (∑ w, if q w i 0 ≠ q w i 1 then μ w else 0) = 2 / 3) ∧
          (∀ i, (∑ w, if q w i 0 ≠ q w i 2 then μ w else 0) ≤ 2 / 3) ∧
          (∀ i, (∑ w, if q w i 0 ≠ q w i 3 then μ w else 0) ≤ 2 / 3) ∧
          ColorRank (lower e) μ Y)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c x := by
  refine half_integral_ratio hx hh ?_ r c hsym hz ht
  intro T P hp D _ u e hbad
  haveI : Nonempty P.parts := Fintype.card_pos_iff.mp (by have := hbad.five_children; omega)
  apply hbad.failure (Equiv.refl _)
  intro k
  obtain ⟨W, _, μ, Y, p, q, hμ, ht', he, hf, ha, hu, hb, hq, h1, h2, h3, ho⟩ :=
    h P hp hbad.five_children u e hbad.incidence hbad.root_simple hbad.regular hbad.six_cut k
  exact rank_rule hbad.incidence hbad.regular k μ Y hμ ht' p q he hf ha hu hb hq h1 h2 h3 ho

#print axioms rank_partition
#print axioms rank_rule
#print axioms half_of_rank_blocks

end CutParityLaw
