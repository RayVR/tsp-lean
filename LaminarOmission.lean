import WeightedTourBudget
import SpareCover
import FreeUncross

/-!
# Minimum load from natural weights

For each natural price vector, one row reaches the target price.
One mixture then reaches the target in each column.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

private theorem real_price_lower {J D : Type} [Fintype J] [Fintype D] (L : J → D → ℕ) (a : ℝ)
    (h : ∀ w : D → ℕ, ∃ j, a * (∑ e, (w e : ℝ)) ≤ ∑ e, (L j e : ℝ) * w e)
    (w : D → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ j, a * (∑ e, w e) ≤ ∑ e, (L j e : ℝ) * w e := by
  by_contra! hlt
  obtain ⟨j₀, _⟩ := h (fun _ => 0)
  let gap : J → ℝ := fun j => a * (∑ e, w e) - ∑ e, (L j e : ℝ) * w e
  obtain ⟨jmin, _, hjmin⟩ := exists_min_image (univ : Finset J) gap ⟨j₀, mem_univ j₀⟩
  have hδ : 0 < gap jmin := sub_pos.mpr (hlt jmin)
  obtain ⟨k, hk⟩ := exists_nat_gt (|a| * (Fintype.card D : ℝ) / gap jmin)
  have hkδ : |a| * (Fintype.card D : ℝ) < (k : ℝ) * gap jmin :=
    (div_lt_iff₀ hδ).mp hk
  let n : D → ℕ := fun e => ⌊(k : ℝ) * w e⌋₊
  obtain ⟨j, hj⟩ := h n
  have hfloor : ∀ e, (n e : ℝ) ≤ (k : ℝ) * w e := fun e =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (hw e))
  have hceil : ∀ e, (k : ℝ) * w e - (n e : ℝ) ≤ 1 := fun e => by
    linarith [Nat.lt_floor_add_one ((k : ℝ) * w e)]
  have hrhs : ∑ e, (L j e : ℝ) * (n e : ℝ) ≤ (k : ℝ) * ∑ e, (L j e : ℝ) * w e := by
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    have hmul := mul_le_mul_of_nonneg_left (hfloor e) (Nat.cast_nonneg (L j e))
    linarith
  have hlhs : a * ((k : ℝ) * ∑ e, w e) - a * ∑ e, (n e : ℝ) ≤ |a| * (Fintype.card D : ℝ) := by
    rw [mul_sum, ← mul_sub, ← sum_sub_distrib]
    calc
      a * ∑ e, ((k : ℝ) * w e - (n e : ℝ))
          = ∑ e, a * ((k : ℝ) * w e - (n e : ℝ)) := mul_sum ..
      _ ≤ ∑ _e : D, |a| := sum_le_sum fun e _ => by
            have h0 : 0 ≤ (k : ℝ) * w e - (n e : ℝ) := sub_nonneg.mpr (hfloor e)
            calc
              a * ((k : ℝ) * w e - (n e : ℝ))
                  ≤ |a| * ((k : ℝ) * w e - (n e : ℝ)) :=
                    mul_le_mul_of_nonneg_right (le_abs_self a) h0
              _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (hceil e) (abs_nonneg a)
              _ = |a| := mul_one |a|
      _ = |a| * (Fintype.card D : ℝ) := by
            rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have hgap : (k : ℝ) * gap jmin ≤ (k : ℝ) * gap j :=
    mul_le_mul_of_nonneg_left (hjmin j (mem_univ j)) (Nat.cast_nonneg k)
  have hgap_eq : (k : ℝ) * gap j = a * ((k : ℝ) * ∑ e, w e) - (k : ℝ) * ∑ e, (L j e : ℝ) * w e := by
    dsimp only [gap]
    ring
  linarith

theorem nat_minimum_load {J D : Type} [Fintype J] [Fintype D] (L : J → D → ℕ) (a : ℝ)
    (h : ∀ w : D → ℕ, ∃ j, a * (∑ e, (w e : ℝ)) ≤ ∑ e, (L j e : ℝ) * w e) :
    ∃ p : J → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      ∀ e, a ≤ ∑ j, p j * (L j e : ℝ) := by
  classical
  obtain ⟨p, hp, hp1, hle⟩ := load_distribution (b := fun _ : D => -a)
    (fun j e => -(L j e : ℝ)) (fun w hw => by
      obtain ⟨j, hj⟩ := real_price_lower L a h w hw
      refine ⟨j, ?_⟩
      simp only [neg_mul, sum_neg_distrib, neg_le_neg_iff, ← mul_sum]
      exact hj)
  refine ⟨p, hp, hp1, fun e => ?_⟩
  simpa only [mul_neg, sum_neg_distrib, neg_le_neg_iff] using hle e

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.nat_minimum_load

/-!
# Cut lengths from shore weights

An integer weight on each proper nonempty shore gives one multiset of cuts.
For each edge set, the total cut length equals the weighted sum of the cut sizes.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

open HalfCuts

omit [Fintype V] in
lemma sum_across (g : E → V × V) (S : Finset V) (B : Finset E) :
    (∑ e ∈ B, HalfCuts.across S (g e).1 (g e).2) = (B ∩ border g S).card := by
  have h : ∀ e ∈ B, HalfCuts.across S (g e).1 (g e).2 = if e ∈ border g S then 1 else 0 := by
    intro e _
    by_cases h1 : (g e).1 ∈ S <;> by_cases h2 : (g e).2 ∈ S <;>
      simp [HalfCuts.across, h1, h2]
  rw [sum_congr rfl h, ← card_filter, filter_mem_eq_inter]

omit [Fintype V] in
private lemma add_copies (g : E → V × V) (S : Finset V) (n : ℕ) (M : Multiset (Finset V)) :
    ∃ M' : Multiset (Finset V),
      (∀ T ∈ M', T = S ∨ T ∈ M) ∧
      M'.card = M.card + n ∧
      ∀ B : Finset E, (∑ e ∈ B, lengthSum M' (g e).1 (g e).2) =
        (∑ e ∈ B, lengthSum M (g e).1 (g e).2) + (B ∩ border g S).card * n := by
  induction n with
  | zero => exact ⟨M, fun _ h => Or.inr h, by simp, fun _ => by simp⟩
  | succ k ih =>
    obtain ⟨M', hmem, hcard, hsum⟩ := ih
    refine ⟨S ::ₘ M', ?_, ?_, fun B => ?_⟩
    · intro T hT
      rcases Multiset.mem_cons.mp hT with rfl | hT
      · exact Or.inl rfl
      · exact hmem T hT
    · simp [hcard, Nat.add_assoc]
    · simp only [lengthSum_cons, sum_add_distrib, sum_across, hsum]
      ring

theorem omission_length (g : E → V × V)
    (w : {U : Finset V // U.Nonempty ∧ U ≠ univ} → ℕ) :
    ∃ M : Multiset (Finset V), (∀ U ∈ M, U.Nonempty ∧ U ≠ univ) ∧
      M.card = ∑ U, w U ∧
      ∀ B : Finset E, (∑ e ∈ B, lengthSum M (g e).1 (g e).2) =
        ∑ U, (B ∩ border g U.val).card * w U := by
  suffices h : ∀ F : Finset {U : Finset V // U.Nonempty ∧ U ≠ univ},
      ∃ M : Multiset (Finset V), (∀ U ∈ M, U.Nonempty ∧ U ≠ univ) ∧
        M.card = ∑ U ∈ F, w U ∧
        ∀ B : Finset E, (∑ e ∈ B, lengthSum M (g e).1 (g e).2) =
          ∑ U ∈ F, (B ∩ border g U.val).card * w U from h univ
  intro F
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp, fun _ => by simp [lengthSum]⟩
  | @insert U F hU ih =>
    obtain ⟨M, hmem, hcard, hsum⟩ := ih
    obtain ⟨M', hmem', hcard', hsum'⟩ := add_copies g U.val (w U) M
    refine ⟨M', ?_, ?_, fun B => ?_⟩
    · intro T hT
      rcases hmem' T hT with rfl | hT
      · exact U.property
      · exact hmem T hT
    · rw [hcard', hcard, sum_insert hU, add_comm]
    · rw [hsum', hsum, sum_insert hU, add_comm]

#print axioms omission_length

end
end RailBridge.Uniform

/-!
# Minimum load from laminar cuts

A length bound on each rooted laminar multiset of cuts gives one mixture.
This mixture gives the same load bound on each proper nonempty shore.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

open HalfCuts
theorem tree_load {I : Type} [Fintype I] (r : V) (g : E → V × V)
    (B : I → Finset E) (m : I → ℕ) (a : ℝ)
    (ht : ∀ M : Multiset (Finset V), (∀ U ∈ M, U.Nonempty ∧ r ∉ U) →
      (∀ U ∈ M, ∀ W ∈ M, Disjoint U W ∨ U ⊆ W ∨ W ⊆ U) →
        ∃ i, a * M.card ≤ (m i : ℝ) *
          ((∑ e ∈ B i, lengthSum M (g e).1 (g e).2 : ℕ) : ℝ)) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      ∀ U : Finset V, U.Nonempty → U ≠ univ →
        a ≤ ∑ i, p i * (m i : ℝ) * ((B i ∩ border g U).card : ℝ) := by
  let L : I → {U : Finset V // U.Nonempty ∧ U ≠ univ} → ℕ :=
    fun i U => m i * (B i ∩ border g U.val).card
  obtain ⟨p, hp, hp1, hle⟩ := nat_minimum_load L a fun w => by
    obtain ⟨M, hM, hcard, hsum⟩ := omission_length g w
    obtain ⟨K, hKcard, hKroot, hKlam, hKle⟩ := HalfCuts.laminar_reduction r M hM
    obtain ⟨i, hi⟩ := ht K hKroot hKlam
    refine ⟨i, ?_⟩
    have hlen : ∑ e ∈ B i, lengthSum K (g e).1 (g e).2 ≤
        ∑ e ∈ B i, lengthSum M (g e).1 (g e).2 :=
      sum_le_sum fun e _ => hKle (g e).1 (g e).2
    have hrhs : (m i : ℝ) * ((∑ e ∈ B i, lengthSum M (g e).1 (g e).2 : ℕ) : ℝ) =
        ∑ U, (L i U : ℝ) * (w U : ℝ) := by
      rw [hsum (B i), Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun U _ => ?_
      simp [L, mul_assoc]
    calc
      a * ∑ U, (w U : ℝ) = a * (K.card : ℝ) := by
        rw [hKcard, hcard, Nat.cast_sum]
      _ ≤ (m i : ℝ) * ((∑ e ∈ B i, lengthSum K (g e).1 (g e).2 : ℕ) : ℝ) := hi
      _ ≤ (m i : ℝ) * ((∑ e ∈ B i, lengthSum M (g e).1 (g e).2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlen) (Nat.cast_nonneg (m i))
      _ = ∑ U, (L i U : ℝ) * (w U : ℝ) := hrhs
  refine ⟨p, hp, hp1, fun U hU1 hU2 => ?_⟩
  simpa [L, mul_assoc] using hle ⟨U, hU1, hU2⟩

#print axioms tree_load

end
end RailBridge.Uniform

/-!
# Two thirds of the edge cost from a mean cut bound

Each row uses all edges at scale one or a set with a connected even complement at scale three.
If all tours cost too much, each row costs at most the total edge cost.

The mean row then gives the required tour.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

/-- Give a constant `2 / 3` tour budget from weighted sets `B i` with scale `1` or `3`. -/
theorem omission_mean {I : Type} [Fintype I] (r : V) (hn : 3 ≤ Fintype.card V)
    (hg : ∀ e, (g e).1 ≠ (g e).2)
    (p : I → ℝ) (B : I → Finset E) (m : I → ℕ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hs : ∀ i, (m i = 1 ∧ B i = univ) ∨
      (m i = 3 ∧ EvenState g (B i)ᶜ ∧ Connected g (B i)ᶜ))
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      3 * ((3 : ℝ)/2 - 1 / (Fintype.card V : ℝ)) ≤
        ∑ i, p i * (m i : ℝ) * ((B i ∩ border g U).card : ℝ)) :
    TourBudget g r (fun _ => 2/3) := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let q : I → ℝ := fun i => p i * (m i : ℝ) / 3
  have hq : ∀ i, 0 ≤ q i := fun i =>
    div_nonneg (mul_nonneg (hp i) (Nat.cast_nonneg _)) (by norm_num)
  have hwt : TourBudget g r (fun e => 2 * Use q B e) := by
    refine RailBridge.weighted_tour_budget g r hn hg (Use q B)
      (fun e => sum_nonneg fun i _ => by split_ifs; exact hq i; exact le_rfl) ?_
    intro f ⟨u, v, huv⟩
    let U : Finset V := univ.filter fun x => f x
    have hne : U.Nonempty := by
      cases hu : f u
      · have hv : f v = true := by cases hv' : f v <;> simp_all
        exact ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
      · exact ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩
    have hnu : U ≠ univ := by
      intro hU
      have hu : f u = true := by simpa [U] using (hU.symm ▸ mem_univ u : u ∈ U)
      have hv : f v = true := by simpa [U] using (hU.symm ▸ mem_univ v : v ∈ U)
      exact huv (hu.trans hv.symm)
    have hfilt : border g U = univ.filter fun e => f (g e).1 ≠ f (g e).2 := by
      ext e
      simp only [border, U, mem_filter, mem_univ, true_and]
      cases f (g e).1 <;> cases f (g e).2 <;> simp
    have hqcut : (3 : ℝ) / 2 - 1 / (Fintype.card V : ℝ) ≤
        ∑ i, q i * ((B i ∩ border g U).card : ℝ) := by
      have hscale :
          3 * ∑ i, q i * ((B i ∩ border g U).card : ℝ) =
            ∑ i, p i * (m i : ℝ) * ((B i ∩ border g U).card : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by dsimp only [q]; ring
      linarith [hcut U hne hnu]
    calc
      (3 : ℝ) / 2 - 1 / (Fintype.card V : ℝ)
          ≤ ∑ i, q i * ((B i ∩ border g U).card : ℝ) := hqcut
      _ = ∑ e ∈ border g U, Use q B e := (use_sum q B (border g U)).symm
      _ = ∑ e, if f (g e).1 ≠ f (g e).2 then Use q B e else 0 := by
        rw [hfilt, sum_filter]
  intro c hcsym hcdiag hcnonneg hctri
  let w : E → ℝ := fun e => c (g e).1 (g e).2
  let W : ℝ := ∑ e, w e
  have hbudget : (∑ e, (2 / 3 : ℝ) * w e) = (2 / 3 : ℝ) * W := (mul_sum _ _ _).symm
  by_contra hno
  have hgt : ∀ l, IsTour r l → (2 / 3 : ℝ) * W < pathCost c r l r := fun l hl =>
    lt_of_not_ge fun hle => hno ⟨l, hl, by rwa [hbudget]⟩
  have hterm : ∀ i, (m i : ℝ) * ∑ e ∈ B i, w e ≤ W := by
    intro i
    rcases hs i with ⟨hm, hB⟩ | ⟨hm, he, hc⟩
    · rw [hm, hB]
      simp [W]
    · obtain ⟨l, hl, hcost⟩ := even_connected_tour r he hc
      have htour : (2 / 3 : ℝ) * W < ∑ e ∈ (B i)ᶜ, w e :=
        (hgt l hl).trans_le (hcost c hcsym hcdiag hctri)
      have hcompl : (∑ e ∈ B i, w e) + (∑ e ∈ (B i)ᶜ, w e) = W :=
        sum_add_sum_compl (B i) w
      rw [hm]
      norm_num
      linarith
  obtain ⟨l₁, hl₁, hcost₁⟩ := hwt c hcsym hcdiag hcnonneg hctri
  have hcost₁' : pathCost c r l₁ r ≤ (2 / 3 : ℝ) * W := by
    calc
      pathCost c r l₁ r ≤ ∑ e, 2 * Use q B e * w e := hcost₁
      _ = 2 * ∑ e, Use q B e * w e := by
        rw [mul_sum]
        exact sum_congr rfl fun e _ => by ring
      _ = 2 * ∑ i, q i * ∑ e ∈ B i, w e := by rw [use_price]
      _ = (2 / 3 : ℝ) * ∑ i, p i * ((m i : ℝ) * ∑ e ∈ B i, w e) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun i _ => by dsimp only [q]; ring
      _ ≤ (2 / 3 : ℝ) * ∑ i, p i * W :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (hp i)) (by norm_num)
      _ = (2 / 3 : ℝ) * W := by rw [← sum_mul, h1, one_mul]
  linarith [hgt l₁ hl₁]

#print axioms omission_mean

end
end RailBridge.Uniform

/-!
# A lower bound on the length of the edges outside a walk

A witness is necessary only for rooted laminar families with a strict bound on the total edge length.
A cut can occur many times. Each family can use a different walk.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

open HalfCuts

/-- The test uses one complement for each short laminar family and applies to all symmetric metrics. -/
theorem laminar_omission (r : V) (hn : 3 ≤ Fintype.card V) (hg : ∀ e, (g e).1 ≠ (g e).2)
    (ht : ∀ M : Multiset (Finset V), (∀ U ∈ M, U.Nonempty ∧ r ∉ U) →
      (∀ U ∈ M, ∀ W ∈ M, Disjoint U W ∨ U ⊆ W ∨ W ⊆ U) →
      ((∑ e, lengthSum M (g e).1 (g e).2 : ℕ) : ℝ) <
        3 * (3 / 2 - 1 / (Fintype.card V : ℝ)) * M.card →
      ∃ B : Finset E, EvenState g Bᶜ ∧ Connected g Bᶜ ∧
        (3 / 2 - 1 / (Fintype.card V : ℝ)) * M.card ≤
          ((∑ e ∈ B, lengthSum M (g e).1 (g e).2 : ℕ) : ℝ)) :
    TourBudget g r (fun _ => 2/3) := by
  classical
  let J := {B : Finset E // EvenState g Bᶜ ∧ Connected g Bᶜ}
  let T : Option J → Finset E := fun i => i.elim univ Subtype.val
  let m : Option J → ℕ := fun i => i.elim 1 (fun _ => 3)
  let a := 3 / 2 - 1 / (Fintype.card V : ℝ)
  obtain ⟨p, hp, hp1, hcut⟩ := tree_load r g T m (3 * a) (by
    intro M hnM hM
    by_cases hs : ((∑ e, lengthSum M (g e).1 (g e).2 : ℕ) : ℝ) < 3 * a * M.card
    · obtain ⟨B, he, hc, hb⟩ := ht M hnM hM hs
      refine ⟨some ⟨B, he, hc⟩, ?_⟩
      change 3 * a * (M.card : ℝ) ≤ ((3 : ℕ) : ℝ) * _
      rw [Nat.cast_ofNat, mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (by norm_num)
    · refine ⟨none, ?_⟩
      change 3 * a * (M.card : ℝ) ≤ ((1 : ℕ) : ℝ) * _
      rw [Nat.cast_one, one_mul]
      exact le_of_not_gt hs)
  refine omission_mean r hn hg p T m hp hp1 ?_ hcut
  rintro (_|i)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, i.2⟩

#print axioms laminar_omission


end
end RailBridge.Uniform

/-!
# Singleton cuts in a multiset of cuts

If the total cut length is small, the multiset has many singleton cuts.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

open HalfCuts

private lemma six_mul_card_le (r : V) (g : E → V × V)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (h6 : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card → 6 ≤ (border g U).card)
    (M : Multiset (Finset V)) (hne : ∀ U ∈ M, U.Nonempty ∧ r ∉ U) :
    6 * M.card ≤ (∑ e, lengthSum M (g e).1 (g e).2) +
      2 * (M.filter fun U => U.card = 1 ∨ Uᶜ.card = 1).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons U M ih =>
    have hU : U.Nonempty ∧ r ∉ U := hne U (Multiset.mem_cons_self U M)
    have hM : ∀ T ∈ M, T.Nonempty ∧ r ∉ T := fun T hT => hne T (Multiset.mem_cons_of_mem hT)
    have hih := ih hM
    have hne_univ : U ≠ univ := fun h => hU.2 (h ▸ mem_univ r)
    have hsum : (∑ e, lengthSum (U ::ₘ M) (g e).1 (g e).2) =
        (border g U).card + ∑ e, lengthSum M (g e).1 (g e).2 := by
      simp only [lengthSum_cons, sum_add_distrib, sum_across, univ_inter]
    rw [Multiset.card_cons, hsum]
    by_cases h1 : U.card = 1 ∨ Uᶜ.card = 1
    · have hb : 4 ≤ (border g U).card := h4 U hU.1 hne_univ
      simp only [Multiset.filter_cons, if_pos h1, Multiset.card_add, Multiset.card_singleton]
      omega
    · simp only [Multiset.filter_cons, if_neg h1, zero_add]
      have ⟨hU1, hUc1⟩ := not_or.mp h1
      have hc1 : 1 ≤ U.card := hU.1.card_pos
      have hc2 : 1 ≤ Uᶜ.card := Finset.card_pos.mpr ⟨r, mem_compl.mpr hU.2⟩
      have hb : 6 ≤ (border g U).card := h6 U (by omega) (by omega)
      omega

theorem heavy_singletons (r : V) (g : E → V × V)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (h6 : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card → 6 ≤ (border g U).card)
    (M : Multiset (Finset V)) (hne : ∀ U ∈ M, U.Nonempty ∧ r ∉ U)
    (h : ((∑ e, lengthSum M (g e).1 (g e).2 : ℕ) : ℝ) <
        3 * (3 / 2 - 1 / (Fintype.card V : ℝ)) * M.card) :
    (3/4 + 3 / (2 * (Fintype.card V : ℝ))) * (M.card : ℝ) <
      ((M.filter fun U => U.card = 1 ∨ Uᶜ.card = 1).card : ℝ) := by
  have hnat : (6 * (M.card : ℝ)) ≤ ((∑ e, lengthSum M (g e).1 (g e).2 : ℕ) : ℝ) +
      2 * ((M.filter fun U => U.card = 1 ∨ Uᶜ.card = 1).card : ℝ) := by
    exact_mod_cast six_mul_card_le r g h4 h6 M hne
  have heq : 2 * ((3 / 4 + 3 / (2 * (Fintype.card V : ℝ))) * (M.card : ℝ)) +
      3 * (3 / 2 - 1 / (Fintype.card V : ℝ)) * (M.card : ℝ) = 6 * (M.card : ℝ) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  linarith

#print axioms heavy_singletons

end
end RailBridge.Uniform
