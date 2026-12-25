import ForcedFee
import CellExchange
import LevelTrade

/-!
# Color changes in the same direction

Start with an arbitrary reference coloring. For each direction of
transfer, test only sets that can move together. A smallest violation
must have a strict interaction across each partition of the set.
Changes in opposite directions can only decrease the upper bound.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {E W I : Type} [Fintype E] [DecidableEq E] [Fintype I]
    {G : E → W × W} {p : I → ℝ} {x : I → E → Bool}

/- A bound on each part implies the bound on their union unless
the value on the union increases strictly across the partition. -/
omit [Fintype E] in
private theorem cover_sum (F : Finset E → ℝ) (v : E → ℝ) (S : Finset E)
    (h : ∀ U ⊆ S, U.Nonempty →
      (∀ R ⊂ U, R.Nonempty → F R + F (U \ R) < F U + F ∅) →
      F U + ∑ e ∈ U, v e ≤ F ∅) :
    F S + ∑ e ∈ S, v e ≤ F ∅ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp
    by_contra! hbad
    have hp : ¬ ∀ R ⊂ S, R.Nonempty → F R + F (S \ R) < F S + F ∅ :=
      fun hr => not_le.mpr hbad (h S Subset.rfl hn hr)
    push_neg at hp
    obtain ⟨R,hr,hne,hge⟩ := hp
    have ha := ih R hr (fun U hu => h U (hu.trans hr.1))
    have hb := ih _ (sdiff_ssubset hr.1 hne)
      (fun U hu => h U (hu.trans sdiff_subset))
    linarith only [ha,hb,hge,hbad,sum_sdiff hr.1 (f := v)]

private theorem transfer_row (hall : Connected G univ) (P : Finset E)
    (t y : E → Bool) (v : E → ℝ) :
    let k (A : Finset E) := (repairRank G A P : ℝ)
    let L := ∑ b, k (color t b)
    let F (b : Bool) (S : Finset E) := k (color t b \ S) + k (color t (!b) ∪ S)
    (∀ b S, S ⊆ P ∩ color t b → S.Nonempty → S ⊆ color y (!b) →
      (∀ R ⊂ S, R.Nonempty → F b R + F b (S \ R) < F b S + L) →
      F b S + ∑ e ∈ S, v e ≤ L) →
    (∑ b, k (color y b)) + (∑ e ∈ P, v e * diff (t e) (y e)) ≤ L := by
  intro k L F h
  let Z (b : Bool) := P ∩ color t b ∩ color y (!b)
  have h₀ (b) : F b ∅ = L := by
    cases b <;> simp [F,L,Fintype.sum_bool,add_comm]
  have h₁ (b) : F b (Z b) + ∑ e ∈ Z b, v e ≤ L := by
    rw [← h₀ b]
    apply cover_sum
    rw [h₀]
    exact fun S hs hn => h b S (hs.trans inter_subset_left) hn (hs.trans inter_subset_right)
  have hd (b : Bool) : k (color t b) + k (color y b) ≤
      k (color t b \ Z b) + k (color t b ∪ Z (!b)) := by
    unfold k
    simp only [repairRank_eq_fee hall]
    have hI : (color t b ∪ Pᶜ) ∩ (color y b ∪ Pᶜ) = (color t b \ Z b) ∪ Pᶜ := by
      ext e
      by_cases h : e ∈ P <;> cases b <;> cases ht : t e <;> cases hy : y e <;>
        simp [color,Z,h,ht,hy]
    have hU : (color t b ∪ Pᶜ) ∪ (color y b ∪ Pᶜ) = (color t b ∪ Z (!b)) ∪ Pᶜ := by
      ext e
      by_cases h : e ∈ P <;> cases b <;> cases ht : t e <;> cases hy : y e <;>
        simp [color,Z,h,ht,hy]
    rw [← hI,← hU]
    exact cross_fee hall _ _
  have heq : (∑ e ∈ P, v e * diff (t e) (y e)) =
      (∑ e ∈ Z true, v e) + ∑ e ∈ Z false, v e := by
    have he (b : Bool) : Z b = P.filter fun e => t e = b ∧ y e = !b := by
      ext e
      simp [Z,color,and_assoc]
    rw [he,he,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    cases ht : t e <;> cases hy : y e <;> norm_num [diff]
  have ht := h₁ true
  have hf := h₁ false
  simp only [F,L,Fintype.sum_bool,Bool.not_true,Bool.not_false] at ht hf
  have hdt := hd true
  have hdf := hd false
  simp only [Bool.not_true,Bool.not_false] at hdt hdf
  rw [heq]
  simp only [L,Fintype.sum_bool]
  linarith only [ht,hf,hdt,hdf]

/-- Use a credit for each edge that changes from a reference coloring.
Only one direction at a time needs a test. The reference coloring need
not have even degrees. Deduct the unused credit bound on a row
of known minimum mass. -/
theorem transfer_cover (hall : Connected G univ) (P : Finset E)
    (hp : p ∈ stdSimplex ℝ I) (x : I → E → Bool) {z : E → Bool} {α : ℝ}
    (hz : α ≤ ∑ i, if x i = z then p i else 0) (t : E → Bool) (v : E → ℝ) :
    let k (A : Finset E) := (repairRank G A P : ℝ)
    let L := ∑ b, k (color t b)
    let F (b : Bool) (S : Finset E) := k (color t b \ S) + k (color t (!b) ∪ S)
    (∀ b S, S ⊆ P ∩ color t b → S.Nonempty → (∃ i, 0 < p i ∧ S ⊆ color (x i) (!b)) →
      (∀ R ⊂ S, R.Nonempty → F b R + F b (S \ R) < F b S + L) →
      F b S + ∑ e ∈ S, v e ≤ L) →
    (∑ i, p i * ∑ b, k (color (x i) b)) +
      (∑ e ∈ P, v e * ∑ i, p i * diff (t e) (x i e)) +
      α * max 0 (L - (∑ b, k (color z b)) - ∑ e ∈ P, v e * diff (t e) (z e)) ≤ L := by
  intro k L F h
  have hv : (∑ e ∈ P, v e * ∑ i, p i * diff (t e) (x i e)) =
      ∑ i, p i * ∑ e ∈ P, v e * diff (t e) (x i e) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => mul_left_comm _ _ _
  let f (y : E → Bool) := (∑ b, k (color y b)) + ∑ e ∈ P, v e * diff (t e) (y e)
  rw [hv,← sum_add_distrib,sub_sub]
  simp only [← mul_add]
  change (∑ i, p i * f (x i)) + α * max 0 (L - f z) ≤ L
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (le_max_left _ _))).trans ?_
  rw [sum_mul,← sum_add_distrib]
  refine (sum_le_sum (s := univ) (g := fun i => p i * L) fun i _ => ?_).trans_eq
    (by rw [← sum_mul,hp.2,one_mul])
  rcases (hp.1 i).eq_or_lt with he|hi
  · simp [← he]
  have hi' : f (x i) ≤ L :=
    transfer_row hall P t (x i) v fun b S hs hn hS => h b S hs hn ⟨i,hi,hS⟩
  by_cases hh : x i = z
  · rw [if_pos hh,← hh,max_eq_right (sub_nonneg.mpr hi')]
    exact le_of_eq (by ring)
  rw [if_neg hh,zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_left hi' hi.le

/-- Order the edges of Y first. The marginal credits attain equality
on Y and the full set T. Each subset satisfies the transfer bound. -/
private theorem credit_prefix (F : Finset E → ℝ)
    (hf : ∀ A B, F A + F B ≤ F (A ∩ B) + F (A ∪ B))
    {T Y : Finset E} (hY : Y ⊆ T) :
    ∃ v : E → ℝ, (∀ R ⊆ T, F R + ∑ e ∈ R, v e ≤ F ∅) ∧
      (∑ e ∈ T, v e) = F ∅ - F T ∧ (∑ e ∈ Y, v e) = F ∅ - F Y := by
  let b (e : E) := ((Fintype.equivFin E) e).val
  have hb : Function.Injective b := Fin.val_injective.comp (Fintype.equivFin E).injective
  have hlt (e) : b e < Fintype.card E := ((Fintype.equivFin E) e).isLt
  let a (e : E) := if e ∈ Y then b e else b e + Fintype.card E
  have ha : Function.Injective a := by
    intro e f h
    apply hb
    have := hlt e
    have := hlt f
    unfold a at h
    split_ifs at h <;> omega
  let L (R : Finset E) (e) := R.filter fun t => a t < a e
  let v (e) := F (L T e) - F (insert e (L T e))
  refine ⟨v,?_,sum_in_order F ha T,?_⟩
  · intro R hR
    rw [add_comm,← le_sub_iff_add_le,← sum_in_order F ha R]
    refine sum_le_sum fun e he => ?_
    have hs : L R e ⊆ L T e := filter_subset_filter _ hR
    have hk := hf (insert e (L R e)) (L T e)
    have hi : insert e (L R e) ∩ L T e = L R e := by
      rw [insert_inter_of_not_mem (by simp [L]),inter_eq_left.mpr hs]
    rw [hi,insert_union,union_eq_right.mpr hs] at hk
    change F (L T e) - F (insert e (L T e)) ≤ F (L R e) - F (insert e (L R e))
    linarith only [hk]
  rw [← sum_in_order F ha Y]
  refine sum_congr rfl fun e he => ?_
  have heq : L T e = L Y e := by
    refine Subset.antisymm ?_ (filter_subset_filter _ hY)
    intro f hh
    have hf := (mem_filter.mp hh).2
    by_cases hn : f ∈ Y
    · exact mem_filter.mpr ⟨hn,hf⟩
    simp only [a,if_neg hn,if_pos he] at hf
    have := hlt e
    omega
  unfold v
  rw [heq]

/-- For an omission set D, write F(S) for the deficit if the live
edges in S have color zero. Put the paid edges of color one in Y.
The unused bound on this row is the sum of the two rank gains
across the division into Y and its complement. -/
theorem row_discount (hall : Connected G univ) (P D : Finset E)
    {Y : Finset E} (hY : Y ⊆ P \ D) :
    let k (A : Finset E) := (repairRank G A P : ℝ)
    let T := P \ D
    let F (S : Finset E) := k (Dᶜ \ S) + k (D ∪ S)
    let R := F ∅ + k ∅ - F Y - F (T \ Y)
    ∃ v : E → ℝ, (∀ S ⊆ T, F S + ∑ e ∈ S, v e ≤ F ∅) ∧
      (∑ e ∈ T, v e) = F ∅ - k ∅ ∧
      0 ≤ R ∧ F ∅ - F (T \ Y) - (∑ e ∈ T \ Y, v e) = R := by
  intro k T F R
  have hk (A B : Finset E) : k A + k B ≤ k (A ∩ B) + k (A ∪ B) := by
    simp only [k,← fee_paid_set hall]
    exact cross_fee hall A B
  have hf (A B : Finset E) : F A + F B ≤ F (A ∩ B) + F (A ∪ B) := by
    have hx := hk (Dᶜ \ A) (Dᶜ \ B)
    have hy := hk (D ∪ A) (D ∪ B)
    rw [show (Dᶜ \ A) ∩ (Dᶜ \ B) = Dᶜ \ (A ∪ B) by ext; simp; tauto,
      show (Dᶜ \ A) ∪ (Dᶜ \ B) = Dᶜ \ (A ∩ B) by ext; simp; tauto] at hx
    rw [show (D ∪ A) ∩ (D ∪ B) = D ∪ (A ∩ B) by ext; simp; tauto,
      show (D ∪ A) ∪ (D ∪ B) = D ∪ (A ∪ B) by ext; simp; tauto] at hy
    unfold F
    linarith only [hx,hy]
  have ht : F T = k ∅ := by
    have hh : D ∪ T ∪ Pᶜ = univ := by ext; simp [T]
    have hh' : (Dᶜ \ T) ∪ Pᶜ = Pᶜ := by ext; simp [T]; tauto
    simp only [F,k,repairRank_eq_fee hall,hh,hh',empty_union,fee_zero hall (fun _ => zero_le_one),
      add_zero]
  obtain ⟨v,hv,h₀,h₁⟩ := credit_prefix F hf hY
  rw [ht] at h₀
  have hs := sum_sdiff hY (f := v)
  have hc := hv (T \ Y) sdiff_subset
  refine ⟨v,hv,h₀,?_⟩
  unfold R
  change (∑ e ∈ T \ Y, v e) + (∑ e ∈ Y, v e) = ∑ e ∈ T, v e at hs
  constructor <;> linarith only [h₀,h₁,hs,hc]

#print axioms row_discount
#print axioms transfer_cover
end
end RailBridge.Paired
