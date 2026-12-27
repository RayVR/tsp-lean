import CycleMixtures.Witness
import QuarticFactors

/-!
# A discount for exits from a free part

In a component of a factor with the free edges, an exit of a part needs
an endpoint in the rest of that component. Each vertex supplies at most two.
Charge a large part less when it has more exits.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {L : ℝ} {X : Finset E}

theorem exits_le
    (h2 : ∀ q : V → ℕ, (∑ e ∈ X, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v)
    {A B : Finset V} (hb : B ⊆ A) (ha : ∀ e ∈ X, (g e).1 ∈ A ↔ (g e).2 ∈ A) :
    (X ∩ border g B).card ≤ 2 * (A \ B).card := by
  let q (v : V) := if v ∈ A \ B then 1 else 0
  have hq : (∑ v, q v) = (A \ B).card := by
    unfold q
    rw [← card_filter,filter_mem_eq_inter,univ_inter]
  rw [← hq, ← h2, ← filter_mem_eq_inter, card_filter]
  refine sum_le_sum fun e he => ?_
  have heq : (g e).1 ∈ A ↔ (g e).2 ∈ A :=
    ha e he
  by_cases hx : (g e).1 ∈ B <;> by_cases hy : (g e).2 ∈ B
  · simp [hx,hy]
  · simp [q,hx,hy,heq.mp (hb hx)]
  · simp [q,hx,hy,heq.mpr (hb hy)]
  · simp [hx,hy]

private def discount (g : E → V × V) (X : Finset E) (B : Finset V) : ℝ :=
  min 5 ((X ∩ border g B).card / (2 : ℝ))

private theorem factor_credit (hL : 10 ≤ L)
    (h2 : ∀ q : V → ℕ, (∑ e ∈ X, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v) :
    Credit g X (fun _ => 1/L) (fun B => discount g X B / L) := by
  have hp : 0 < L := by linarith
  intro B
  have ht : discount g X B ≤ 5 := min_le_left _ _
  refine ⟨(div_le_iff₀ hp).mpr (by linarith),fun A hb ha => ?_⟩
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  have h : ((X ∩ border g B).card : ℝ) ≤ 2 * ((A \ B).card : ℝ) := by
    exact_mod_cast exits_le h2 hb ha
  exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (by linarith)) hp.le

omit [Fintype V] in
private theorem discount_sum (g : E → V × V) (X : Finset E) (B : Finset V) :
    min 5 ((border g B).card / (2 : ℝ)) ≤ discount g X B + discount g (univ \ X) B := by
  have h : ((X ∩ border g B).card : ℝ) + (((univ \ X) ∩ border g B).card : ℝ) =
      (border g B).card := by
    have he : (univ \ X) ∩ border g B = border g B \ X := by ext; simp; tauto
    rw [he,inter_comm]
    exact_mod_cast card_inter_add_card_sdiff (border g B) X
  unfold discount
  simp only [min_def]
  split_ifs <;> linarith

open Paired

omit [DecidableEq E] in
theorem ShortSides.light (hs : ShortSides g L) (hg : Quartic g) (hL : 4 ≤ L)
    {t : ℝ} (ht : 0 < t) (B : Finset V) (hB : (∑ _ ∈ B, t) ≤ ∑ _ ∈ univ \ B, t)
    (hi : (border g B).card < 10) : (B.card : ℝ) ≤ L := by
  simp only [sum_const,nsmul_eq_mul] at hB
  have hc := le_of_mul_le_mul_right hB ht
  have hsub : B.card ≤ (univ \ B).card := by exact_mod_cast hc
  by_cases hn : B.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy⟩ := card_pos.mp ((card_pos.mpr ⟨x,hx⟩).trans_le hsub)
    have hb := hg.cuts (fun v => decide (v ∈ B)) ⟨x,y,by simp [hx,(mem_sdiff.mp hy).2]⟩
    rw [← card_border_boundary] at hb
    obtain ⟨k,he⟩ := even_border (CycleMidpoint.quartic_even hg) B
    have hh := hs B
    dsimp only at hh
    rw [min_eq_left hc] at hh
    obtain h|h|h : (border g B).card = 4 ∨ (border g B).card = 6 ∨
        (border g B).card = 8 := by omega
    · linarith [hh.1 h]
    · linarith [hh.2.1 h]
    · linarith [hh.2.2 h]
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  linarith

private theorem exit_bound (hg : Quartic g) (hs : ShortSides g (L-5/2)) (hL : 10 ≤ L)
    (B : Finset V) (hB : (∑ _ ∈ B, (2:ℝ)/L) ≤ ∑ _ ∈ univ \ B, (2:ℝ)/L) :
    min (∑ _ ∈ B, (2:ℝ)/L) (2 - discount g X B/L - discount g (univ \ X) B/L)
      ≤ (2*L-5)/L := by
  have hp : 0 < L := by linarith
  by_cases hi : 10 ≤ (border g B).card
  · refine (min_le_right _ _).trans ?_
    have hh := discount_sum g X B
    have h : (10:ℝ) ≤ (border g B).card := by exact_mod_cast hi
    rw [min_eq_left (by linarith : (5:ℝ) ≤ (border g B).card/2)] at hh
    field_simp
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  refine (min_le_left _ _).trans ?_
  have ht := hs.light hg (by linarith) (by positivity) B hB (lt_of_not_ge hi)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hp.le

theorem unit_charge {X : Finset E} {t : ℝ} (ht : 0 < t)
    (hx : ∀ A ∈ (clusters g X univ).parts, t ≤ (A.card : ℝ)) :
    Covers g X (fun _ => 1/t) := by
  refine ⟨fun z => by positivity,fun A hA => ?_⟩
  simp only [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact (one_le_div ht).mpr (hx A hA)

omit [DecidableEq E] in
theorem ShortSides.exit_fits (hs : ShortSides g (L-5/2)) (hg : Quartic g) (hL : 10 ≤ L) :
    Fits g (fun _ => 2/L) ((2*L-5)/L) ((32*L-160)/(51*L-160)) ((8*L-21)/(51*L-160)) := by
  have hc : (2*L-5)/L ≤ 2*(L-5/2)/L := by rw [show 2*L-5 = 2*(L-5/2) by ring]
  have hp := hs.capped_fits hg (by linarith) (by linarith : 0 < L) hc
  rwa [show 32*(L-5/2)-80 = 32*L-160 by ring,
    show 32*(L-5/2)+19*L-80 = 51*L-160 by ring, show 8*(L-5/2)-1 = 8*L-21 by ring] at hp

/-- The certificate uses half the exit count in each row, up to five per part. -/
theorem exit_witness (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ShortSides g (L-5/2)) (hL : 10 ≤ L) {x : E → Bool}
    (hx : ∀ q : V → ℕ, (∑ e ∈ color x false, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v)
    (hlen : ∀ i, ∀ A ∈ (clusters g (color x i) univ).parts, L ≤ (A.card : ℝ)) :
    Witness g x ((32*L-160)/(51*L-160)) ((8*L-21)/(51*L-160)) := by
  have hdeg (i : Bool) (q : V → ℕ) :
      (∑ e ∈ color x i, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v := by
    cases i
    · exact hx q
    rw [← other_color]
    have h := sum_sdiff (subset_univ (color x false)) (f := fun e => q (g e).1 + q (g e).2)
    rw [hx,hg.regular hl] at h
    exact Nat.add_right_cancel (h.trans (show 4 * ∑ v, q v = 2 * ∑ v, q v + 2 * ∑ v, q v by omega))
  have hd : 0 < 51*L-160 := by linarith
  have hp : 0 < L := by linarith
  refine ⟨hg,hl,fun i => evenState_of_deg_two (hdeg i),⟨div_nonneg (by linarith) hd.le,
    (div_le_iff₀ hd).mpr (by linarith)⟩,?_,fun _ _ => 1/L,fun _ => 2/L,
    fun i B => discount g (color x i) B/L,(2*L-5)/L,
    fun i => unit_charge hp (hlen i),?_,fun i => factor_credit hL (hdeg i),?_,hs.exit_fits hg hL⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · intro z
    rw [← add_div]
    norm_num
  · intro B hB
    dsimp only
    rw [← other_color]
    exact exit_bound hg hs hL B hB

theorem exit_ratio (hL : 10 ≤ L) :
    (67*L-202)/(51*L-160) = 1 + 2*((8*L-21)/(51*L-160)) := by
  have hd : 0 < 51*L-160 := by linarith
  field_simp
  ring

#print axioms exit_witness

end
end RailBridge.CycleMixture
