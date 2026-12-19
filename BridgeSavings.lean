import ThirdConnection
import BridgeColors

/-!
# A low-cost spanning subgraph without bridges

A connected set costs at most `2/k` of the total positive price.
One color class costs at most `2/k` of the remaining positive price.
Edges at full weight stay in the graph.
-/

namespace RailBridge

open Finset

variable {V E : Type} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
private theorem cheap_color {k : ℕ} (hk : 3 ≤ k) (S : Finset E) (c : E → Finset (Fin k))
    (hc : ∀ e, (c e).card ≤ 2) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) :
    ∃ b : Fin k, (1 - 2 / (k : ℝ)) * ∑ e ∈ S, p e ≤
      ∑ e ∈ S.filter (fun e => b ∉ c e), p e := by
  have hpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let f := fun b => ∑ e ∈ S.filter (fun e => b ∈ c e), p e
  obtain ⟨b,_,hb⟩ := exists_min_image (univ : Finset (Fin k)) f
    ⟨⟨0, by omega⟩,mem_univ _⟩
  have hbound : f b ≤ 2 / (k : ℝ) * ∑ e ∈ S, p e := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hpos,mul_comm]
    calc
      (k : ℝ) * f b = ∑ _i : Fin k, f b := by simp
      _ ≤ ∑ i, f i := sum_le_sum hb
      _ = ∑ e ∈ S, ((c e).card : ℝ) * p e := by
        simp only [f,sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
      _ ≤ 2 * ∑ e ∈ S, p e := by
        rw [mul_sum]
        exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hc e) (hp e)
  refine ⟨b,?_⟩
  have hx := sum_filter_add_sum_filter_not S (fun e => b ∈ c e) p
  unfold f at hbound
  linarith

omit [DecidableEq E] in
/-- A cut with two edges can occur only if the two weights are one. -/
theorem three_of_weights (d : E → V × V) (a : E → ℝ) (hu : ∀ i, a i ≤ 1)
    (hcut : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      2 ≤ ∑ i, if g (d i).1 ≠ g (d i).2 then a i else 0)
    (g : V → Bool) (hg : ∃ i j, g i ≠ g j)
    (hs : ((univ.filter fun i => a i = 1).filter fun i => g (d i).1 ≠ g (d i).2).card ≤ 1) :
    3 ≤ (univ.filter fun i => g (d i).1 ≠ g (d i).2).card := by
  let S := univ.filter fun i => a i = 1
  let P := fun i => g (d i).1 ≠ g (d i).2
  let A := univ.filter P
  have h : (2 : ℝ) ≤ ∑ i ∈ A, a i := by simpa only [A,P,sum_filter] using hcut g hg
  have hb : (∑ i ∈ A, a i) ≤ ∑ _i ∈ A, (1:ℝ) := sum_le_sum fun i _ => hu i
  by_contra! hn
  have hl : (∑ _i ∈ A, (1:ℝ)) ≤ 2 := by
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show A.card ≤ 2 from Nat.le_of_lt_succ hn)
  have hsub : A ⊆ S.filter P := by
    intro i hi
    have he : a i = 1 := by
      by_contra he
      have ht : (∑ j ∈ A, a j) < ∑ _j ∈ A, (1:ℝ) :=
        sum_lt_sum (fun j _ => hu j) ⟨i,hi,lt_of_le_of_ne (hu i) he⟩
      exact (not_lt.mpr h) (ht.trans_le hl)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,(mem_filter.mp hi).2⟩
  have hl' : A.card ≤ 1 := (card_le_card hsub).trans hs
  have hr : (∑ _i ∈ A, (1 : ℝ)) ≤ 1 := by simpa using (show (A.card : ℝ) ≤ 1 by exact_mod_cast hl')
  linarith only [h,hb,hr]

/-- Each cut with at most one fixed edge has at least k edges. -/
theorem bridgeless_prices [Fintype V] [DecidableEq V] [Nonempty V]
    (d : E → V × V) (k : ℕ) (hk : 3 ≤ k) (a w : E → ℝ)
    (ha : ∀ i, 1 - (1 - 2 / (k : ℝ)) ^ 2 ≤ a i) (hu : ∀ i, a i ≤ 1)
    (hcut : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      ((univ.filter fun i => a i = 1).filter fun i => g (d i).1 ≠ g (d i).2).card ≤ 1 →
      k ≤ (univ.filter fun i => g (d i).1 ≠ g (d i).2).card) :
    ∃ K : Finset E,
      (∀ g : V → Bool, (∃ i j, g i ≠ g j) →
        2 ≤ (K.filter fun e => g (d e).1 ≠ g (d e).2).card) ∧
      (∑ e ∈ K, w e) ≤ ∑ e, a e * w e := by
  classical
  let S := univ.filter fun i => a i = 1
  let p := fun i => if i ∈ S then 0 else max (w i) 0
  have hpos (i) : 0 ≤ p i := by unfold p; split <;> simp
  obtain ⟨U,hT,hu'⟩ := cheap_connection d k (by omega) S (fun g hg hs => hcut g hg (by
    have hz : (S.filter fun i => g (d i).1 ≠ g (d i).2) = ∅ :=
      filter_eq_empty_iff.mpr (fun i hi => fun h => h (hs i hi))
    change (S.filter fun i => g (d i).1 ≠ g (d i).2).card ≤ 1
    simp [hz])) p hpos
  let T := S ∪ U
  have ht : (∑ i ∈ T, p i) ≤ 2 / (k : ℝ) * ∑ i, p i := by
    have he : (∑ i ∈ T, p i) = ∑ i ∈ U, p i := by
      symm
      apply sum_subset subset_union_right
      intro i hi hn
      simp [p,(mem_union.mp hi).resolve_right hn]
    rw [he]
    exact hu'.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))
      (sum_nonneg fun i _ => hpos i))
  obtain ⟨c,hcard,hc⟩ := bridge_colors k hk T hT (fun g hg h1 => hcut g hg
    ((card_le_card (filter_subset_filter _ (show S ⊆ T from subset_union_left))).trans h1.le))
  obtain ⟨b,hb⟩ := cheap_color hk Tᶜ c hcard p hpos
  let C := Tᶜ.filter fun i => b ∉ c i
  let L := C.filter fun i => 0 < w i
  have hsave : ∑ i ∈ L, w i = ∑ i ∈ C, p i := by
    unfold L
    rw [sum_filter]
    refine sum_congr rfl fun i hci => ?_
    have hns : i ∉ S := fun hiS => (mem_compl.mp (mem_filter.mp hci).1) (mem_union_left _ hiS)
    by_cases h : 0 < w i
    · simp [h,p,hns,max_eq_left h.le]
    simp [h,p,hns,max_eq_right (le_of_not_gt h)]
  refine ⟨Lᶜ,hc b Lᶜ ?_,?_⟩
  · intro i hi
    apply mem_compl.mpr
    intro hl
    obtain ⟨h,b'⟩ := mem_filter.mp (mem_filter.mp hl).1
    exact hi.elim (mem_compl.mp h) (fun h' => b' h')
  let t : ℝ := 1 - 2 / (k : ℝ)
  have hgap : (∑ i, w i) - (∑ i, a i * w i) ≤ t ^ 2 * ∑ i, p i := by
    rw [← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hs : i ∈ S
    · simp [p,hs,(mem_filter.mp hs).2]
    simp only [p,if_neg hs]
    rcases le_total 0 (w i) with h | h
    · rw [max_eq_left h]
      have hle : 1 - t ^ 2 ≤ a i := ha i
      nlinarith [mul_le_mul_of_nonneg_right hle h]
    rw [max_eq_right h]
    nlinarith [hu i]
  have hs := sum_add_sum_compl T p
  have hw := sum_add_sum_compl L w
  have ht' : t * (∑ i, p i) ≤ ∑ i ∈ Tᶜ, p i := by
    unfold t
    linarith only [ht,hs]
  have ht0 : 0 ≤ t := by
    have hr : (3 : ℝ) ≤ k := by exact_mod_cast hk
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℝ) < k)).mpr (by linarith))
  have hbound : t ^ 2 * ∑ i, p i ≤ ∑ i ∈ C, p i := by
    rw [pow_two,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht' ht0) hb
  linarith only [hw,hsave,hgap,hbound]

#print axioms bridgeless_prices
end RailBridge
