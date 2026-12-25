import ForcedFee
import CellExchange
import LevelTrade

/-!
# Color differences that reduce the rank available for repairs

Add a set of edges to each color, in the same order.
Only the opposite color can benefit from the next addition.
If a second edge has that color, include it in the price calculation.
At unit prices this counts pairs that become parallel after contraction.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V W E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype I]
    {g : E → V × V} {G : E → W × W} {u : V} {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ}
    {c : (E → Bool) → ℝ} {ρ : ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}
    {P K : Finset E} {l : ℝ} {a : E → ℕ}

private theorem add_color_edge (hall : Connected G univ) (w : E → ℝ)
    (T : Finset E) (e f : E) (y : E → Bool) :
    let d (A : Finset E) := fee G w A - fee G w (insert e A)
    (∑ b, d (T ∪ color y b)) + diff (y e) (y f) * (d T - d (insert f T)) ≤ d T := by
  intro d
  have hz : d (T ∪ color y (y e)) = 0 := by
    have he : e ∈ T ∪ color y (y e) := mem_union_right _ (by simp [color])
    simp [d,insert_eq_of_mem he]
  have he : (∑ b, d (T ∪ color y b)) = d (T ∪ color y (!y e)) := by
    rw [Fintype.sum_bool]
    cases h : y e <;> simp [h] at hz ⊢ <;> simp [hz]
  rw [he]
  by_cases h : y e = y f
  · simp only [diff,h,ite_true,zero_mul,add_zero]
    exact price_drop hall w e subset_union_left
  have hf : f ∈ color y (!y e) := by
    cases h₁ : y e <;> cases h₂ : y f <;> simp [color,h₁,h₂] at h ⊢
  have hh : d (T ∪ color y (!y e)) ≤ d (insert f T) :=
    price_drop hall w e (insert_subset (mem_union_right _ hf) subset_union_left)
  simp only [diff,if_neg h,one_mul]
  linarith only [hh]

/-- A different second edge can certify the discount at each position.
The second edge can lie outside the ordered set. -/
theorem ordered_fee (hall : Connected G univ) (w : E → ℝ) (K : Finset E)
    (ha : Function.Injective a) (f : E → E) (y : E → Bool) :
    let T (e : E) := K.filter fun t => a t < a e
    let d (A : Finset E) (e : E) := fee G w A - fee G w (insert e A)
    let b (e : E) := d (T e) e - d (insert (f e) (T e)) e
    (∑ c, (fee G w (color y c) - fee G w (K ∪ color y c))) +
      (∑ e ∈ K, diff (y e) (y (f e)) * b e) ≤ fee G w ∅ - fee G w K := by
  intro T d b
  have hcost (c) : (∑ e ∈ K, d (T e ∪ color y c) e) =
      fee G w (color y c) - fee G w (K ∪ color y c) := by
    simpa only [empty_union,insert_union] using
      sum_in_order (fun A => fee G w (A ∪ color y c)) ha K
  simp only [← hcost]
  rw [sum_comm,← sum_add_distrib,← sum_in_order (fee G w) ha K]
  exact sum_le_sum fun e _ => add_color_edge hall w (T e) e (f e) y

/-- At any set of paid edges the same order bounds the decrease of the
mean deficit. The distribution need not be optimal. -/
theorem ordered_rank (hall : Connected G univ) (P K : Finset E) (ha : Function.Injective a)
    (f : E → E) (hp : p ∈ stdSimplex ℝ I) (x : I → E → Bool) :
    let k (A : Finset E) := (repairRank G A P : ℝ)
    let T (e : E) := K.filter fun t => a t < a e
    let d (A : Finset E) (e : E) := k A - k (insert e A)
    let b (e : E) := d (T e) e - d (insert (f e) (T e)) e
    (∑ i, p i * ∑ c, k (color (x i) c)) -
      (∑ i, p i * ∑ c, (repairRank G (color (x i) c) (P \ K) : ℝ)) +
      (∑ e ∈ K, sep p x e (f e) * b e) ≤ k ∅ - k K := by
  intro k T d b
  have heq (S) : (repairRank G S (P \ K) : ℝ) = k (K ∪ S) := by
    unfold k
    rw [repairRank_eq_fee hall,repairRank_eq_fee hall]
    congr 1
    ext e
    simp
    tauto
  have hrow (i) : (∑ c, k (color (x i) c)) - (∑ c, k (K ∪ color (x i) c)) +
      (∑ e ∈ K, diff (x i e) (x i (f e)) * b e) ≤ k ∅ - k K := by
    have hh := ordered_fee hall (fun e => if e ∈ P then 1 else 0) K ha f (x i)
    simpa only [fee_paid_set hall,sum_sub_distrib] using hh
  have ht : (∑ e ∈ K, sep p x e (f e) * b e) =
      ∑ i, p i * ∑ e ∈ K, diff (x i e) (x i (f e)) * b e := by
    simp only [sep,rate,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp only [heq,ht]
  rw [← sum_sub_distrib,← sum_add_distrib]
  simp only [← mul_sub,← mul_add]
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hp.1 i)).trans_eq
    (by rw [← sum_mul,hp.2,one_mul])

variable [Fintype W] [DecidableEq W] [Nonempty W]

/-- This bound uses a single optimal distribution at each level. Each
pair that becomes parallel takes its separation probability from the
rank available for repairs, even if the second edge lies outside K. -/
theorem BalancedTest.order_bound
    (h : BalancedTest g u r s w c ρ p x H)
    (hall : Connected G univ) (hg : ∀ S, Connected G S ↔ Away g u S)
    (hl : 0 ≤ l) (hp : ∀ e, e ∈ P ↔ l < w e) (hs : K ⊆ P)
    (ha : Function.Injective a) (f : E → E) :
    let k (A : Finset E) := (repairRank G A P : ℝ)
    let T (e : E) := K.filter fun t => a t < a e
    let d (A : Finset E) (e : E) := k A - k (insert e A)
    let b (e : E) := d (T e) e - d (insert (f e) (T e)) e
    ρ * K.card + (∑ e ∈ K, sep p x e (f e) * b e) ≤ k ∅ - k K := by
  intro k T d b
  have hu := ordered_rank hall P K ha f h.mass x
  dsimp only at hu
  rw [h.level_eq hall hg hl hp] at hu
  have hv := h.rank_bound hall hg (P \ K)
  rw [card_sdiff hs,Nat.cast_sub (card_le_card hs)] at hv
  refine le_trans ?_ hu
  exact add_le_add (by linarith only [hv]) le_rfl

/-- A forest edge counts if a separated partner can replace it after
the previous contractions. Count all such replacements in one order. -/
theorem BalancedTest.order_count
    (h : BalancedTest g u r s w c ρ p x H)
    (hall : Connected G univ) (hg : ∀ S, Connected G S ↔ Away g u S)
    (hl : 0 ≤ l) (hp : ∀ e, e ∈ P ↔ l < w e) (hs : K ⊆ P) (hne : K.Nonempty)
    (ha : Function.Injective a) {B : Finset E} (hb : B ⊆ K)
    (hB : ∀ e ∈ B,
      let T := K.filter fun t => a t < a e
      repairRank G (insert e T) P < repairRank G T P ∧
      ∃ f, 2/3 ≤ sep p x e f ∧
        repairRank G (insert e (insert f T)) P = repairRank G (insert f T) P) :
    K.card + 4 * B.card + 6 * repairRank G K P < 6 * repairRank G ∅ P := by
  let T (e : E) := K.filter fun t => a t < a e
  let k (A : Finset E) := (repairRank G A P : ℝ)
  let d (A : Finset E) (e : E) := k A - k (insert e A)
  classical
  let f (e : E) := if he : e ∈ B then (hB e he).2.choose else e
  let b (e : E) := d (T e) e - d (insert (f e) (T e)) e
  have hh : (∑ _e ∈ B, (2:ℝ)/3) ≤ ∑ e ∈ K, sep p x e (f e) * b e := by
    rw [← sum_subset hb (show ∀ e ∈ K, e ∉ B → sep p x e (f e) * b e = 0 from
        fun e _ he => by simp [f,he,sep,rate,diff])]
    refine sum_le_sum fun e he => ?_
    have hf := (hB e he).2.choose_spec
    have hsep : (2:ℝ)/3 ≤ sep p x e (f e) := by simpa [f,he] using hf.1
    have hpar : k (insert e (insert (f e) (T e))) = k (insert (f e) (T e)) := by
      simp only [k,f,dif_pos he,T,hf.2]
    have hdrop : k (insert e (T e)) + 1 ≤ k (T e) := by
      unfold k
      exact_mod_cast (show repairRank G (insert e (T e)) P + 1 ≤ repairRank G (T e) P from
        (hB e he).1)
    have hb' : 1 ≤ b e := by
      unfold b d
      linarith only [hdrop,hpar]
    exact hsep.trans (le_mul_of_one_le_right (by linarith only [hsep]) hb')
  rw [sum_const,nsmul_eq_mul] at hh
  have hu : ρ * K.card + (∑ e ∈ K, sep p x e (f e) * b e) ≤ k ∅ - k K :=
    h.order_bound hall hg hl hp hs ha f
  have hpos : (0:ℝ) < K.card := by exact_mod_cast hne.card_pos
  have hlt : (K.card : ℝ) + 4 * B.card + 6 * k K < 6 * k ∅ := by
    linarith only [hh,hu,mul_lt_mul_of_pos_right h.high hpos]
  unfold k at hlt
  exact_mod_cast hlt

#print axioms BalancedTest.order_count
#print axioms ordered_rank
#print axioms BalancedTest.order_bound
end
end RailBridge.Paired
