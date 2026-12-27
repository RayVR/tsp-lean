import SixBlocks.Lift
import TripleLines.Tours
import SpareCover
import CycleMidpoint.Contacts

/-!
# Twelve tours without repairs on the edges between blocks

A quotient of minimum cut six has two connected complementary
even edge sets. Reuse their colors for all three prescriptions.
Each block can also omit one internal edge from its repair budget.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}

open TSPRealTours FractionalCuts

/-- The rank budget survives expansion. Each block can distribute
one unit of saving among its internal edges. -/
theorem lift_budget [Nonempty V] (hg : Quartic g)
    (hl : Function.Surjective l) (hr : ∀ i, Responds g (block l i))
    (x : Fin 3 → E → Bool) (hx : ∀ j, EvenState (Prod.map l l ∘ g) (color (x j) true))
    (m : ℕ) (z : E → ℕ)
    (hz : ∀ i, ∀ Q ⊆ inside g (block l i), m * (Q.card - 1) ≤ ∑ e ∈ Q, z e)
    (hq : ∀ Q ⊆ changes g l,
        m * 2 * (∑ i : Fin 3 × Bool, repairRank (Prod.map l l ∘ g) (color (x i.1) i.2) Q) ≤
        ∑ e ∈ Q, z e) :
    ∃ p : Fin 3 → E → Bool, (∀ j b, EvenState g (color (p j) b)) ∧
      (∀ j e, l (g e).1 ≠ l (g e).2 → p j e = x j e) ∧
      ∀ P : Finset E, m * 2 * (∑ i : Fin 3 × Bool, repairRank g (color (p i.1) i.2) P) ≤
        ∑ e ∈ P, z e := by
  obtain ⟨p,hp,ha,hh⟩ := lift_rank hg hl hr x hx
  refine ⟨p,hp,ha,fun P => ?_⟩
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left m (hh P)).trans ?_
  have hs := sum_le_sum (s := univ) (fun i _ => hz i (inside g (block l i) ∩ P) inter_subset_left)
  rw [← mul_sum] at hs
  rw [mul_add,← mul_assoc,← internal_count g l P z,add_comm]
  exact Nat.add_le_add hs (hq _ inter_subset_right)

#print axioms lift_budget

/-- The links of the quotient form two closed spanning trails.
Each link belongs to exactly one trail. -/
def TwoSpanningCircuits (g : E → V × V) : Prop :=
  ∃ X : Finset E, Connected g X ∧ EvenState g X ∧ Connected g Xᶜ ∧ EvenState g Xᶜ

omit [DecidableEq V] in
theorem of_three_spanning {q : E → V × V} (he : EvenState q univ)
    (W : Fin 3 → Finset E) (hw : ∀ j, Connected q (W j))
    (hu : ∀ e, (∑ j, if e ∈ W j then 1 else 0 : ℕ) ≤ 1) :
    TwoSpanningCircuits q := by
  obtain ⟨X,_,_,h⟩ := spare_parity he W hw hu
  exact ⟨X,h⟩

theorem quotient_circuits (hg : Quartic g) (hl : Function.Surjective l)
    (hcut : ∀ A : Finset I, A.Nonempty → A ≠ univ →
      6 ≤ (border (Prod.map l l ∘ g) A).card) :
    TwoSpanningCircuits (Prod.map l l ∘ g) := by
  have hc := quotient_connected hl (connected_of_four_cuts hg.cuts)
  obtain ⟨W,hw,hu⟩ := spare_rank hc (fun _ => 0) (by simp) (fun U h h' => by
    simpa only [sum_const_zero,add_zero] using hcut U h h')
  exact of_three_spanning (fun f => CycleMidpoint.quartic_even hg (f ∘ l)) W hw hu

theorem quotient_budget [Nonempty V] (hg : Quartic g)
    (hl : Function.Surjective l) (hr : ∀ i, Responds g (block l i))
    (hq : TwoSpanningCircuits (Prod.map l l ∘ g))
    (m : ℕ) (z : E → ℕ)
    (hz : ∀ i, ∀ Q ⊆ inside g (block l i), m * (Q.card - 1) ≤ ∑ e ∈ Q, z e) :
    ∃ p : Fin 3 → E → Bool, (∀ j b, EvenState g (color (p j) b)) ∧
      ∀ P : Finset E, m * 2 * (∑ i : Fin 3 × Bool, repairRank g (color (p i.1) i.2) P) ≤
        ∑ e ∈ P, z e := by
  let q := Prod.map l l ∘ g
  have hall := connected_of_four_cuts hg.cuts
  have hc : Connected q univ := quotient_connected hl hall
  obtain ⟨X,hx,heX,hy,_⟩ := hq
  let x (_ : Fin 3) (e : E) := decide (e ∈ X)
  have hx' (j) : color (x j) true = X := by ext; simp [x,color]
  have hzero (i : Fin 3 × Bool) (P : Finset E) :
      repairRank q (color (x i.1) i.2) P = 0 := by
    apply (repairRank_eq_zero_iff hc _ _).mpr
    apply connected_mono _ subset_union_left
    cases i with
    | mk j b =>
      cases b
      · change Connected q (color (x j) false)
        rw [show color (x j) false = Xᶜ by ext; simp [x,color]]
        exact hy
      rw [hx' j]
      exact hx
  obtain ⟨p,hp,_,hP⟩ := lift_budget hg hl hr x
    (fun j => by rw [hx' j];exact heX) m z hz (by
      intro P _
      change m * 2 * (∑ i : Fin 3 × Bool, repairRank q (color (x i.1) i.2) P) ≤ _
      simp [hzero])
  exact ⟨p,hp,hP⟩

theorem quotient_tours [Nontrivial V] (hg : Quartic g)
    (hl : Function.Surjective l) (hr : ∀ i, Responds g (block l i))
    (hq : TwoSpanningCircuits (Prod.map l l ∘ g))
    (Z : Finset E) (hz : ∀ i, (inside g (block l i) ∩ Z).card ≤ 1) (r : V) :
    ∃ L : Fin 2 × Fin 3 × Bool → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (L i) r) / 12 ≤
        4 / 3 * objective c (graphPoint 4 g) - (∑ e ∈ Z ∪ changes g l, c (g e).1 (g e).2) / 6 := by
  let R := Z ∪ changes g l
  let z (e) := if e ∈ R then 0 else 1
  have hsum (Q : Finset E) : (∑ e ∈ Q, z e) = (Q \ R).card := by
    rw [sdiff_eq_filter,card_filter]
    simp [z]
  obtain ⟨p,hp,hP⟩ := quotient_budget hg hl hr hq 1 z (by
    intro i Q hq
    have hs : Q ∩ R ⊆ inside g (block l i) ∩ Z := by
      intro e he
      obtain ⟨h₁,h₂⟩ := mem_inter.mp he
      refine mem_inter.mpr ⟨hq h₁,(mem_union.mp h₂).resolve_right ?_⟩
      obtain ⟨hu,hv⟩ := mem_inside.mp (hq h₁)
      exact fun h => (mem_filter.mp h).2 ((mem_block.mp hu).trans (mem_block.mp hv).symm)
    rw [hsum]
    have := (card_le_card hs).trans (hz i)
    have := card_sdiff_add_card_inter Q R
    omega)
  exact twelve_saved (connected_of_four_cuts hg.cuts) hp r R (fun Q => (hP Q).trans_eq (hsum Q))

#print axioms quotient_tours

/-- A bound on the number of internal edges per block gives a
strict margin that does not depend on the order of the quotient. -/
theorem uniform_tours [Nontrivial V] (hg : Quartic g)
    (hl : Function.Surjective l) (hr : ∀ i, Responds g (block l i))
    (hq : TwoSpanningCircuits (Prod.map l l ∘ g))
    (m : ℕ) (hm : 0 < m) (hm' : ∀ i, (inside g (block l i)).card ≤ m) (r : V) :
    ∃ L : Fin (m * 2) × Fin 3 × Bool → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (L i) r) / (12 * m) ≤
        (4 / 3 - 1 / (3 * m)) * objective c (graphPoint 4 g) -
          (m - 1 : ℝ) / (6 * m) * ∑ e ∈ changes g l, c (g e).1 (g e).2 := by
  let z (e : E) := if e ∈ changes g l then 0 else m - 1
  obtain ⟨p,hp,hP⟩ := quotient_budget hg hl hr hq m z (by
    intro i Q hq
    have he (e) (h : e ∈ Q) : z e = m - 1 := by
      obtain ⟨hu,hv⟩ := mem_inside.mp (hq h)
      have hn : e ∉ changes g l := fun h' => (mem_filter.mp h').2
        ((mem_block.mp hu).trans (mem_block.mp hv).symm)
      exact if_neg hn
    rw [sum_congr rfl he,sum_const,smul_eq_mul]
    have := (card_le_card hq).trans (hm' i)
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_comm m]
    omega)
  obtain ⟨L,hL,hcost⟩ := paired_tours (connected_of_four_cuts hg.cuts) hp r (m*2) z hP
  refine ⟨L,hL,fun c cs cz cn ct => ?_⟩
  have hs := hcost c cs cz cn ct
  let w (e : E) := c (g e).1 (g e).2
  have he (e : E) : ((3 * (m*2) + 2 * z e : ℕ) : ℝ) * c (g e).1 (g e).2 =
      (8 * m - 2) * w e - 2 * (m - 1 : ℝ) * (if e ∈ changes g l then w e else 0) := by
    unfold z w
    split <;> push_cast [Nat.cast_sub (show 1 ≤ m from hm)] <;> ring
  simp_rw [he] at hs
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter] at hs
  rw [graphPoint_cost _ _ _ cs]
  unfold w at hs
  push_cast
  have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 12 * (m : ℝ))).trans_eq ?_
  field_simp
  ring

#print axioms uniform_tours

end
end RailBridge.SixBlock
