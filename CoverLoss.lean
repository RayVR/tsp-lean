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
not have even degrees. Deduct the unused bound on a prescribed
part of the distribution. -/
theorem transfer_cover (hall : Connected G univ) (P : Finset E)
    (hp : p ∈ stdSimplex ℝ I) (x : I → E → Bool)
    {A : ((E → Bool) → ℝ) → ℝ}
    (hz : ∀ f, (∀ z, 0 ≤ f z) → A f ≤ ∑ i, p i * f (x i)) (t : E → Bool) (v : E → ℝ) :
    let k (A : Finset E) := (repairRank G A P : ℝ)
    let L := ∑ b, k (color t b)
    let F (b : Bool) (S : Finset E) := k (color t b \ S) + k (color t (!b) ∪ S)
    (∀ b S, S ⊆ P ∩ color t b → S.Nonempty → (∃ i, 0 < p i ∧ S ⊆ color (x i) (!b)) →
      (∀ R ⊂ S, R.Nonempty → F b R + F b (S \ R) < F b S + L) →
      F b S + ∑ e ∈ S, v e ≤ L) →
    (∑ i, p i * ∑ b, k (color (x i) b)) +
      (∑ e ∈ P, v e * ∑ i, p i * diff (t e) (x i e)) +
      A (fun z => max 0 (L - (∑ b, k (color z b)) - ∑ e ∈ P, v e * diff (t e) (z e))) ≤ L := by
  intro k L F h
  have hv : (∑ e ∈ P, v e * ∑ i, p i * diff (t e) (x i e)) =
      ∑ i, p i * ∑ e ∈ P, v e * diff (t e) (x i e) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => mul_left_comm _ _ _
  let f (y : E → Bool) := (∑ b, k (color y b)) + ∑ e ∈ P, v e * diff (t e) (y e)
  rw [hv,← sum_add_distrib]
  simp only [← mul_add,sub_sub]
  change (∑ i, p i * f (x i)) + A (fun z => max 0 (L - f z)) ≤ L
  refine (add_le_add le_rfl (hz _ (fun z => le_max_left _ _))).trans ?_
  rw [← sum_add_distrib]
  refine (sum_le_sum (s := univ) (g := fun i => p i * L) fun i _ => ?_).trans_eq
    (by rw [← sum_mul,hp.2,one_mul])
  rcases (hp.1 i).eq_or_lt with he|hi
  · simp [← he]
  have hi' : f (x i) ≤ L :=
    transfer_row hall P t (x i) v fun b S hs hn hS => h b S hs hn ⟨i,hi,hS⟩
  rw [max_eq_right (sub_nonneg.mpr hi')]
  exact le_of_eq (by ring)

/-- Process edges in decreasing order of frequency. The credits
attain equality on each set above a threshold and on T. -/
private theorem credit_prefix (F : Finset E → ℝ)
    (hf : ∀ A B, F A + F B ≤ F (A ∩ B) + F (A ∪ B))
    {T : Finset E} {n : ℕ} {t : E → ℕ} (ht : ∀ e, t e ≤ n) :
    ∃ v : E → ℝ, (∀ R ⊆ T, F R + ∑ e ∈ R, v e ≤ F ∅) ∧
      (∑ e ∈ T, v e) = F ∅ - F T ∧ ∀ i : Fin n,
        (∑ e ∈ T.filter (fun e => i.val < t e), v e) =
          F ∅ - F (T.filter (fun e => i.val < t e)) := by
  let b (e : E) := ((Fintype.equivFin E) e).val
  have hb : Function.Injective b := Fin.val_injective.comp (Fintype.equivFin E).injective
  have hlt (e) : b e < Fintype.card E := ((Fintype.equivFin E) e).isLt
  let a (e : E) := (n - t e) * Fintype.card E + b e
  have hlt' {e f} (h : t e < t f) : a f < a e := by
    have := ht f
    have h' := Nat.mul_le_mul_right (Fintype.card E) (show n - t f + 1 ≤ n - t e by omega)
    rw [add_mul,one_mul] at h'
    have := hlt f
    unfold a
    omega
  have ha : Function.Injective a := by
    intro e f h
    rcases lt_trichotomy (t e) (t f) with hh|hh|hh
    · exact ((hlt' hh).ne h.symm).elim
    · apply hb
      unfold a at h
      rw [hh] at h
      omega
    exact ((hlt' hh).ne h).elim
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
  intro i
  let Y := T.filter fun e => i.val < t e
  have hY : Y ⊆ T := filter_subset _ _
  rw [← sum_in_order F ha Y]
  refine sum_congr rfl fun e he => ?_
  have heq : L T e = L Y e := by
    refine Subset.antisymm ?_ (filter_subset_filter _ hY)
    intro f hh
    obtain ⟨hf,hfe⟩ := mem_filter.mp hh
    have hle : t e ≤ t f := le_of_not_gt (fun h => (not_le_of_gt (hlt' h)) hfe.le)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hf,lt_of_lt_of_le (mem_filter.mp he).2 hle⟩,hfe⟩
  unfold v
  rw [heq]

/-- Sort a family of live sets Y by the number of occurrences
of each edge. The sum of the unused bounds equals the decrease
from the actual row costs and these nested sets. -/
theorem row_discount (hall : Connected G univ) (P D : Finset E)
    {n : ℕ} {Y : Fin n → Finset E} (hY : ∀ i, Y i ⊆ P \ D) :
    let k (A : Finset E) := (repairRank G A P : ℝ)
    let T := P \ D
    let F (S : Finset E) := k (Dᶜ \ S) + k (D ∪ S)
    let U (i : Fin n) := T.filter fun e => i.val < (univ.filter fun j => e ∈ Y j).card
    let R := ∑ i, (F ∅ + k ∅ - F (U i) - F (T \ Y i))
    ∃ v : E → ℝ, (∀ S ⊆ T, F S + ∑ e ∈ S, v e ≤ F ∅) ∧
      (∑ e ∈ T, v e) = F ∅ - k ∅ ∧ 0 ≤ R ∧
      (∑ i, max 0 (F ∅ - F (T \ Y i) - ∑ e ∈ T \ Y i, v e)) = R := by
  intro k T F U R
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
  let t (e) := (univ.filter fun i => e ∈ Y i).card
  have htn (e) : t e ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨v,hv,h₀,h₁⟩ := credit_prefix F hf (T := T) htn
  rw [ht] at h₀
  have hsum : (∑ i, ∑ e ∈ Y i, v e) = ∑ i, ∑ e ∈ U i, v e := by
    have hfilter (i) : (∑ e ∈ Y i, v e) = ∑ e ∈ T, if e ∈ Y i then v e else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hY i)]
    simp only [hfilter,U,sum_filter]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    have hcard : (univ.filter fun i : Fin n => i.val < t e).card = t e := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_fin_lt_of_le (htn e)
    rw [← sum_filter,← sum_filter,sum_const,sum_const,hcard]
  have hs (i) : max 0 (F ∅ - F (T \ Y i) - ∑ e ∈ T \ Y i, v e) =
      (F ∅ + k ∅ - F (U i) - F (T \ Y i)) + (∑ e ∈ Y i, v e) - ∑ e ∈ U i, v e := by
    have hc := hv (T \ Y i) sdiff_subset
    have hsum' : (∑ e ∈ T \ Y i, v e) + (∑ e ∈ Y i, v e) = ∑ e ∈ T, v e :=
      sum_sdiff (hY i)
    have hi : (∑ e ∈ U i, v e) = F ∅ - F (U i) := h₁ i
    rw [max_eq_right (by linarith only [hc])]
    linarith only [hsum',h₀,hi]
  refine ⟨v,hv,h₀,?_⟩
  refine (and_iff_right_of_imp ?_).mpr ?_
  · intro hh
    rw [← hh]
    exact sum_nonneg fun _ _ => le_max_left _ _
  simp only [hs,sum_sub_distrib,sum_add_distrib,hsum,add_sub_cancel_right,R]

#print axioms row_discount
#print axioms transfer_cover
end
end RailBridge.Paired
