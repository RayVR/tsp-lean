import ThirdConnection
import BridgeColors

/-!
# A low-cost spanning subgraph without bridges

A connected set costs at most two thirds of the total positive price.
One color has a third or more of the positive price on the other edges.
-/

namespace RailBridge

open Finset

variable {V E : Type} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
private theorem expensive_color (S : Finset E) (c : E → Fin 3) (w : E → ℝ) :
    ∃ b, (∑ e ∈ S, w e) ≤ 3 * ∑ e ∈ S.filter (fun e => c e = b), w e := by
  let f := fun a => ∑ e ∈ S.filter (fun e => c e = a), w e
  obtain ⟨b,_,hb⟩ := exists_max_image (univ : Finset (Fin 3)) f univ_nonempty
  refine ⟨b,?_⟩
  calc
    ∑ e ∈ S, w e = ∑ a, f a := (sum_fiberwise S c w).symm
    _ ≤ ∑ _a : Fin 3, f b := sum_le_sum hb
    _ = 3 * f b := by simp

/-- Keep two or more edges on each cut. Each edge has its own target fraction. -/
theorem bridgeless_prices [Fintype V] [DecidableEq V] [Nonempty V]
    (d : E → V × V) (a w : E → ℝ) (ha : ∀ i, 8/9 ≤ a i) (hu : ∀ i, a i ≤ 1)
    (hcut : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      2 ≤ ∑ i, if g (d i).1 ≠ g (d i).2 then a i else 0) :
    ∃ K : Finset E,
      (∀ g : V → Bool, (∃ i j, g i ≠ g j) →
        2 ≤ (K.filter fun e => g (d e).1 ≠ g (d e).2).card) ∧
      (∑ e ∈ K, w e) ≤ ∑ e, a e * w e := by
  classical
  let S := univ.filter fun i => a i = 1
  let p := fun i => if i ∈ S then 0 else max (w i) 0
  have hpos (i) : 0 ≤ p i := by unfold p; split <;> simp
  have h3 (g : V → Bool) (hg : ∃ i j, g i ≠ g j)
      (hs : (S.filter fun i => g (d i).1 ≠ g (d i).2).card ≤ 1) :
      3 ≤ (univ.filter fun i => g (d i).1 ≠ g (d i).2).card := by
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
  obtain ⟨U,hT,hu'⟩ := cheap_connection d S (fun g hg hs => h3 g hg (by
    have hz : (S.filter fun i => g (d i).1 ≠ g (d i).2) = ∅ :=
      filter_eq_empty_iff.mpr (fun i hi => fun h => h (hs i hi))
    simp [hz])) p hpos
  let T := S ∪ U
  have ht : 3 * (∑ i ∈ T, p i) ≤ 2 * ∑ i, p i := by
    have he : (∑ i ∈ T, p i) = ∑ i ∈ U, p i := by
      symm
      apply sum_subset subset_union_right
      intro i hi hn
      simp [p,(mem_union.mp hi).resolve_right hn]
    rwa [he]
  obtain ⟨c,hc⟩ := bridge_colors T hT (fun g hg h1 => h3 g hg
    ((card_le_card (filter_subset_filter _ (show S ⊆ T from subset_union_left))).trans h1.le))
  obtain ⟨b,hb⟩ := expensive_color Tᶜ c p
  let C := Tᶜ.filter fun i => c i = b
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
    exact hi.elim (mem_compl.mp h) (fun h' => h' b')
  have hgap : ∑ i, w i - ∑ i, a i * w i ≤ (∑ i, p i) / 9 := by
    rw [← sum_sub_distrib,div_eq_mul_inv,sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases hs : i ∈ S
    · simp [p,hs,(mem_filter.mp hs).2]
    simp only [p,if_neg hs]
    rcases le_total 0 (w i) with h | h
    · rw [max_eq_left h]
      nlinarith [ha i]
    rw [max_eq_right h]
    nlinarith [hu i]
  have hs := sum_add_sum_compl T p
  have hw := sum_add_sum_compl L w
  change (∑ i ∈ Tᶜ, p i) ≤ 3 * ∑ i ∈ C, p i at hb
  linarith only [hs,hw,ht,hb,hsave,hgap]

#print axioms bridgeless_prices
end RailBridge
