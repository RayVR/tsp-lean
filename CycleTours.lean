import PairBase
import PrefixParity
import RegularGraphPoint

/-!
# Exact tours from degree-two cycles

A connected loopless edge set of degree two is a Hamiltonian cycle.
Its edge sum is the cost of one fixed tour for all symmetric cost tables.
-/

namespace RailBridge.Paired

open Finset TSPRealTours FractionalCuts

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E]

omit [Nontrivial V] in
theorem even_of_degree_two {g : E → V × V} {T : Finset E}
    (hdeg : ∀ v, (T ∩ star g v).card = 2) : EvenState g T := by
  intro f
  simp_rw [edge_sum_star]
  rw [sum_comm]
  refine sum_eq_zero fun v _ => ?_
  have hswap :
      (∑ e ∈ T, if decide ((g e).1 = v) ≠ decide ((g e).2 = v) then f v else 0) =
        ((T ∩ star g v).card : ZMod 2) * f v := by
    rw [← filter_mem_eq_inter,card_eq_sum_ones,Nat.cast_sum,sum_filter,sum_mul]
    refine sum_congr rfl fun e _ => ?_
    by_cases hv : e ∈ star g v <;> simp [hv,star] at *
  rw [hswap,hdeg]
  change (2 : ZMod 2) * f v = 0
  have htwo : (2 : ZMod 2) = 0 := rfl
  rw [htwo,zero_mul]

omit [Nontrivial V] in
private theorem cycle_edge_card {g : E → V × V} (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (T : Finset E) (hdeg : ∀ v, (T ∩ star g v).card = 2) :
    T.card = Fintype.card V := by
  have hedge (e : E) :
      (∑ v : V, if e ∈ star g v then 1 else 0) = 2 := by
    have hpoint (v : V) :
        (if e ∈ star g v then 1 else 0) =
          (if (g e).1 = v then 1 else 0) + (if (g e).2 = v then 1 else 0) := by
      by_cases h₁ : (g e).1 = v <;> by_cases h₂ : (g e).2 = v
      · exact absurd (h₁.trans h₂.symm) (hloop e)
      · simp [star,h₁,h₂]
      · simp [star,h₁,h₂]
      · simp [star,h₁,h₂]
    simp_rw [hpoint,sum_add_distrib]
    simp
  have hcount :
      (∑ v : V, (T ∩ star g v).card) = 2 * T.card := by
    calc
      (∑ v : V, (T ∩ star g v).card) =
          ∑ v : V, ∑ e ∈ T, if e ∈ star g v then 1 else 0 := by
            apply sum_congr rfl
            intro v _
            rw [← filter_mem_eq_inter,card_eq_sum_ones,sum_filter]
      _ = ∑ e ∈ T, ∑ v : V, if e ∈ star g v then 1 else 0 := by
            rw [sum_comm]
      _ = 2 * T.card := by simp [hedge,Nat.mul_comm]
  rw [show (∑ v : V, (T ∩ star g v).card) = 2 * Fintype.card V by
    simp [hdeg,Nat.mul_comm]] at hcount
  omega

private theorem signed_parity_bound {g : E → V × V}
    (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (hcard : Fintype.card E = Fintype.card V) (r : V)
    (heven : ∀ f : V → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = 0)
    (hconn : ∀ f : V → Bool, (∀ e, f (g e).1 = f (g e).2) →
      ∀ i j, f i = f j) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      pathCost c r l r ≤ ∑ e, c (g e).1 (g e).2 := by
  obtain ⟨l,hl,hmetric⟩ := RailBridge.parity_tour r g heven hconn
  refine ⟨l,hl,fun c hc => ?_⟩
  let B : ℝ := ∑ u : V, ∑ v : V, |c u v|
  let M : ℝ := 3 * B
  let d : V → V → ℝ := fun i j => if i = j then 0 else c i j + M
  have hB : 0 ≤ B :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => abs_nonneg (c u v)
  have hbound (u v : V) : |c u v| ≤ B := by
    have h₁ : |c u v| ≤ ∑ w : V, |c u w| :=
      single_le_sum (fun w _ => abs_nonneg (c u w)) (mem_univ v)
    have h₂ : (∑ w : V, |c u w|) ≤ B :=
      single_le_sum (fun x _ => sum_nonneg fun w _ => abs_nonneg (c x w)) (mem_univ u)
    exact h₁.trans h₂
  have hsym (i j : V) : d i j = d j i := by
    by_cases hij : i = j
    · subst j
      simp [d]
    · simp [d,hij,Ne.symm hij,hc i j]
  have hdiag (i : V) : d i i = 0 := by simp [d]
  have htri (i j k : V) : d i k ≤ d i j + d j k := by
    by_cases hik : i = k
    · subst k
      by_cases hij : i = j
      · subst j
        simp [d]
      · have hji : j ≠ i := Ne.symm hij
        have h₁ := abs_le.mp (hbound i j)
        have h₂ := abs_le.mp (hbound j i)
        simp only [d,if_pos rfl,if_neg hij,if_neg hji,M]
        linarith
    · by_cases hij : i = j
      · subst j
        simp [d]
      · by_cases hjk : j = k
        · subst k
          simp [d]
        · have h₁ := abs_le.mp (hbound i k)
          have h₂ := abs_le.mp (hbound i j)
          have h₃ := abs_le.mp (hbound j k)
          simp only [d,if_neg hik,if_neg hij,if_neg hjk,M]
          linarith
  have hd_le : pathCost d r l r ≤ ∑ e, d (g e).1 (g e).2 :=
    hmetric d hsym hdiag htri
  obtain ⟨b,hrb⟩ := exists_ne r
  have hdiff : pathCost d r l r - pathCost c r l r = ∑ _ : V, M := by
    have hpot := tourCost_of_potential (fun u v => d u v - c u v) (fun _ => M / 2)
      (fun u v huv => by simp only [d,if_neg huv]; ring) r b hrb.symm l hl
    rw [pathCost_sub] at hpot
    rw [hpot,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hrhs : (∑ e, d (g e).1 (g e).2) =
      (∑ e, c (g e).1 (g e).2) + ∑ _ : V, M := by
    calc
      (∑ e, d (g e).1 (g e).2) = ∑ e, (c (g e).1 (g e).2 + M) := by
        apply sum_congr rfl
        intro e _
        simp [d,hloop e]
      _ = (∑ e, c (g e).1 (g e).2) + ∑ _ : E, M := sum_add_distrib
      _ = (∑ e, c (g e).1 (g e).2) + ∑ _ : V, M := by simp [hcard]
  linarith

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
private theorem pathCost_neg (c : V → V → ℝ) (a z : V) (l : List V) :
    pathCost (fun i j => -c i j) a l z = -pathCost c a l z := by
  induction l generalizing a with
  | nil => simp [pathCost]
  | cons b l ih => simp only [pathCost,ih]; ring

/-- A connected even graph with as many edges as vertices gives an exact signed tour. -/
theorem tour_of_edge_count {g : E → V × V}
    (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (hcard : Fintype.card E = Fintype.card V) (r : V)
    (heven : ∀ f : V → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = 0)
    (hconn : ∀ f : V → Bool, (∀ e, f (g e).1 = f (g e).2) →
      ∀ i j, f i = f j) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      pathCost c r l r = ∑ e, c (g e).1 (g e).2 := by
  obtain ⟨l,hl,hle⟩ := signed_parity_bound hloop hcard r heven hconn
  refine ⟨l,hl,fun c hc => le_antisymm (hle c hc) ?_⟩
  have hn := hle (fun i j => -c i j) (fun i j => congrArg Neg.neg (hc i j))
  rw [pathCost_neg, sum_neg_distrib] at hn
  exact neg_le_neg_iff.mp hn

/-- A connected loopless degree-two edge set gives one fixed Hamiltonian tour. -/
theorem cycle_tour {g : E → V × V} (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (T : Finset E) (hT : Connected g T)
    (hdeg : ∀ v, (T ∩ star g v).card = 2) (r : V) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → pathCost c r l r = ∑ e ∈ T, c (g e).1 (g e).2 := by
  let h : ↑T → V × V := fun e => g e.1
  have heven : ∀ f : V → ZMod 2, (∑ e : ↑T, (f (h e).1 + f (h e).2)) = 0 := by
    intro f
    rw [sum_coe_sort T (fun e => f (g e).1 + f (g e).2)]
    exact even_of_degree_two hdeg f
  have hconn : ∀ f : V → Bool, (∀ e : ↑T, f (h e).1 = f (h e).2) →
      ∀ i j, f i = f j := by
    intro f hf
    exact hT f (fun e he => hf ⟨e,he⟩)
  have hcard : Fintype.card ↑T = Fintype.card V := by
    rw [Fintype.card_coe,cycle_edge_card hloop T hdeg]
  obtain ⟨l,hl,heq⟩ := tour_of_edge_count (g := h) (fun e => hloop e.1) hcard r heven hconn
  refine ⟨l,hl,fun c hc _ => ?_⟩
  rw [heq c hc, sum_coe_sort T (fun e => c (g e).1 (g e).2)]

/-- Two complementary degree-two cycles give the exact half mixture of two tours. -/
theorem cycle_pair_tours {g : E → V × V} (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (T : Finset E) (hT : Connected g T) (hTc : Connected g Tᶜ)
    (hdeg : ∀ v, (T ∩ star g v).card = 2)
    (hdegc : ∀ v, (Tᶜ ∩ star g v).card = 2) (r : V) :
    ∃ l : Bool → List V, (∀ b, IsTour r (l b)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        objective c (graphPoint 4 g) =
          (pathCost c r (l false) r + pathCost c r (l true) r) / 2 := by
  obtain ⟨l₀,hl₀,hc₀⟩ := cycle_tour hloop T hT hdeg r
  obtain ⟨l₁,hl₁,hc₁⟩ := cycle_tour hloop Tᶜ hTc hdegc r
  let l : Bool → List V := fun b => if b then l₁ else l₀
  refine ⟨l,fun b => by cases b <;> simp [l,hl₀,hl₁],fun c hc hd => ?_⟩
  change objective c (graphPoint 4 g) =
    (pathCost c r l₀ r + pathCost c r l₁ r) / 2
  rw [graphPoint_cost 4 g c hc,hc₀ c hc hd,hc₁ c hc hd]
  rw [← sum_add_sum_compl T]
  ring

#print axioms even_of_degree_two
#print axioms tour_of_edge_count
#print axioms cycle_tour
#print axioms cycle_pair_tours

end
end RailBridge.Paired
