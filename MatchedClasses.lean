import JoinMass

/-!
# Joint law by class

Each element is in one class.
Each class has the same total mass on the two sides and obeys the mass bound.
-/

namespace RailBridge.Join
open Finset
open scoped Classical

variable {I J K A : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]

omit [Fintype K] in
private lemma joint_of_class (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (m : I → K) (n : J → K) (k : K)
    (hmk : (∑ i, if m i = k then p i else 0) = ∑ j, if n j = k then q j else 0)
    (L : I → A → Prop) (R : J → A → Prop)
    (hl : ∀ i a b, L i a → L i b → a = b)
    (hr : ∀ j a b, R j a → R j b → a = b)
    (hbk : ∀ a, (∑ i, if m i = k ∧ L i a then p i else 0) +
      (∑ j, if n j = k ∧ R j a then q j else 0) ≤ ∑ i, if m i = k then p i else 0) :
    ∃ w : I → J → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = if m i = k then p i else 0) ∧
      (∀ j, ∑ i, w i j = if n j = k then q j else 0) ∧
      ∀ i j, 0 < w i j → Compatible L R i j := by
  let pk : I → ℝ := fun i => if m i = k then p i else 0
  let qk : J → ℝ := fun j => if n j = k then q j else 0
  let M : ℝ := ∑ i, pk i
  have hpk : ∀ i, 0 ≤ pk i := fun i => by
    dsimp only [pk]
    split_ifs
    · exact hp i
    · exact le_rfl
  have hqk : ∀ j, 0 ≤ qk j := fun j => by
    dsimp only [qk]
    split_ifs
    · exact hq j
    · exact le_rfl
  have hM : 0 ≤ M := sum_nonneg fun i _ => hpk i
  rcases hM.eq_or_lt with hM0 | hMpos
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun i => ?_, fun j => ?_,
      fun _ _ h => (lt_irrefl _ h).elim⟩
    · have hp0 : ∀ i ∈ univ, pk i = 0 :=
        (sum_eq_zero_iff_of_nonneg fun x _ => hpk x).mp hM0.symm
      simpa [pk] using (hp0 i (mem_univ i)).symm
    · have hqM : ∑ j, qk j = 0 := hmk.symm.trans hM0.symm
      have hq0 : ∀ j ∈ univ, qk j = 0 :=
        (sum_eq_zero_iff_of_nonneg fun y _ => hqk y).mp hqM
      simpa [qk] using (hq0 j (mem_univ j)).symm
  · have hMne : M ≠ 0 := hMpos.ne'
    let p' : I → ℝ := fun i => pk i / M
    let q' : J → ℝ := fun j => qk j / M
    have hp' : ∀ i, 0 ≤ p' i := fun i => div_nonneg (hpk i) hMpos.le
    have hq' : ∀ j, 0 ≤ q' j := fun j => div_nonneg (hqk j) hMpos.le
    have hp1 : ∑ i, p' i = 1 := by
      simp only [p', ← sum_div]
      exact div_self hMne
    have hq1 : ∑ j, q' j = 1 := by
      simp only [q', ← sum_div]
      change (∑ j, qk j) / M = 1
      rw [← hmk]
      exact div_self hMne
    have hb' : ∀ a, (∑ i, if L i a then p' i else 0) + (∑ j, if R j a then q' j else 0) ≤ 1 := by
      intro a
      have hL : ∀ i, (if L i a then p' i else 0) = (if m i = k ∧ L i a then p i else 0) / M := by
        intro i
        dsimp only [p', pk]
        by_cases h1 : m i = k <;> by_cases h2 : L i a <;> simp [h1, h2]
      have hR : ∀ j, (if R j a then q' j else 0) = (if n j = k ∧ R j a then q j else 0) / M := by
        intro j
        dsimp only [q', qk]
        by_cases h1 : n j = k <;> by_cases h2 : R j a <;> simp [h1, h2]
      simp_rw [hL, hR, ← sum_div, ← add_div]
      exact (div_le_one hMpos).mpr (hbk a)
    obtain ⟨u, hu0, hu1, hu2, huc⟩ := (joint_iff L R hl hr p' q' hp' hq' hp1 hq1).mpr hb'
    refine ⟨fun i j => M * u i j, fun i j => mul_nonneg hMpos.le (hu0 i j), fun i => ?_,
      fun j => ?_, fun i j h => huc i j (pos_of_mul_pos_right h hMpos.le)⟩
    · rw [← mul_sum, hu1]
      exact mul_div_cancel₀ _ hMne
    · rw [← mul_sum, hu2]
      exact mul_div_cancel₀ _ hMne

theorem joint_of_classes (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (m : I → K) (n : J → K)
    (hm : ∀ k, (∑ i, if m i = k then p i else 0) = ∑ j, if n j = k then q j else 0)
    (L : I → A → Prop) (R : J → A → Prop)
    (hl : ∀ i a b, L i a → L i b → a = b)
    (hr : ∀ j a b, R j a → R j b → a = b)
    (hb : ∀ k a, (∑ i, if m i = k ∧ L i a then p i else 0) +
      (∑ j, if n j = k ∧ R j a then q j else 0) ≤ ∑ i, if m i = k then p i else 0) :
    ∃ w : I → J → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = p i) ∧ (∀ j, ∑ i, w i j = q j) ∧
      ∀ i j, 0 < w i j → m i = n j ∧ Compatible L R i j := by
  have hex : ∀ k, ∃ wk : I → J → ℝ, (∀ i j, 0 ≤ wk i j) ∧
      (∀ i, ∑ j, wk i j = if m i = k then p i else 0) ∧
      (∀ j, ∑ i, wk i j = if n j = k then q j else 0) ∧
      ∀ i j, 0 < wk i j → Compatible L R i j :=
    fun k => joint_of_class p q hp hq m n k (hm k) L R hl hr (hb k)
  choose W hW0 hW1 hW2 hWc using hex
  refine ⟨fun i j => ∑ k, W k i j, fun i j => sum_nonneg fun k _ => hW0 k i j, ?_, ?_, ?_⟩
  · intro i
    rw [sum_comm]
    simp_rw [hW1]
    simp
  · intro j
    rw [sum_comm]
    simp_rw [hW2]
    simp
  · intro i j hij
    have hk : ∃ k, 0 < W k i j := by
      by_contra hall
      push_neg at hall
      have hzero : ∑ k, W k i j = 0 :=
        sum_eq_zero fun k _ => le_antisymm (hall k) (hW0 k i j)
      linarith
    obtain ⟨k, hwk⟩ := hk
    have hmi : m i = k := by
      by_contra hne
      have hle : W k i j ≤ ∑ j', W k i j' :=
        single_le_sum (fun j' _ => hW0 k i j') (mem_univ j)
      rw [hW1 k i, if_neg hne] at hle
      linarith
    have hnj : n j = k := by
      by_contra hne
      have hle : W k i j ≤ ∑ i', W k i' j :=
        single_le_sum (fun i' _ => hW0 k i' j) (mem_univ i)
      rw [hW2 k j, if_neg hne] at hle
      linarith
    exact ⟨hmi.trans hnj.symm, hWc k i j hwk⟩

#print axioms joint_of_classes

end RailBridge.Join

/-! The joint distribution keeps each pair of boundary patterns equal. -/

namespace RailBridge.Join
open Finset
open scoped Classical

variable {I J K A : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]

/-- Equal classes and compatible splits hold on each sample of the joint law. -/
theorem matched_samples (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (m : I → K) (n : J → K)
    (hm : ∀ k, (∑ i, if m i = k then p i else 0) = ∑ j, if n j = k then q j else 0)
    (L : I → A → Prop) (R : J → A → Prop)
    (hl : ∀ i a b, L i a → L i b → a = b)
    (hr : ∀ j a b, R j a → R j b → a = b)
    (hb : ∀ k a, (∑ i, if m i = k ∧ L i a then p i else 0) +
      (∑ j, if n j = k ∧ R j a then q j else 0) ≤ ∑ i, if m i = k then p i else 0) :
    ∃ (W : Type) (_ : Fintype W) (ρ : W → ℝ) (i : W → I) (j : W → J),
      (∀ w, 0 ≤ ρ w) ∧ (∀ w, m (i w) = n (j w) ∧ Compatible L R (i w) (j w)) ∧
      (∀ f : I → ℝ, (∑ w, ρ w * f (i w)) = ∑ a, p a * f a) ∧
      (∀ f : J → ℝ, (∑ w, ρ w * f (j w)) = ∑ b, q b * f b) := by
  obtain ⟨w, hw, hwi, hwj, hc⟩ := joint_of_classes p q hp hq m n hm L R hl hr hb
  have hzero {a : I} {b : J} (hab : ¬ 0 < w a b) : w a b = 0 :=
    le_antisymm (le_of_not_gt hab) (hw a b)
  have hsub (g : I → J → ℝ) (hg : ∀ a b, ¬ 0 < w a b → g a b = 0) :
      (∑ x : {x : I × J // 0 < w x.1 x.2}, g x.1.1 x.1.2) = ∑ a, ∑ b, g a b := by
    rw [← Fintype.sum_prod_type (f := fun x : I × J => g x.1 x.2),
      ← sum_subtype (univ.filter fun x : I × J => 0 < w x.1 x.2) (fun _ => by simp)
        (fun x : I × J => g x.1 x.2),
      sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : 0 < w x.1 x.2
    · simp [hx]
    · simp [hx, hg x.1 x.2 hx]
  refine ⟨{x : I × J // 0 < w x.1 x.2}, inferInstance, fun x => w x.1.1 x.1.2,
    fun x => x.1.1, fun x => x.1.2, fun x => hw x.1.1 x.1.2, fun x => hc _ _ x.2, ?_, ?_⟩
  · intro f
    rw [hsub (fun a b => w a b * f a) fun a b hab => by simp [hzero hab]]
    exact sum_congr rfl fun a _ => by rw [← sum_mul, hwi a]
  · intro f
    rw [hsub (fun a b => w a b * f b) fun a b hab => by simp [hzero hab], sum_comm]
    exact sum_congr rfl fun b _ => by rw [← sum_mul, hwj b]

#print axioms matched_samples

end RailBridge.Join
