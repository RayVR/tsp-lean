import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import NullMoments

namespace OddConditioning

open Finset

section Covered

variable {I : Type*} [DecidableEq I]

/-- Vertices that occur in one or more ordered pairs of `S`. -/
def covered (S : Finset (I × I)) : Finset I :=
  S.image Prod.fst ∪ S.image Prod.snd

@[simp] private lemma covered_empty : covered (∅ : Finset (I × I)) = ∅ := by
  simp [covered]

lemma covered_insert (u v : I) (S : Finset (I × I)) :
    covered (insert (u, v) S) = insert u (insert v (covered S)) := by
  ext x
  simp [covered]
  tauto

private lemma covered_insert_swap (u v : I) (S : Finset (I × I)) :
    covered (insert (u, v) S) = covered (insert (v, u) S) := by
  rw [covered_insert, covered_insert, insert_comm]

lemma covered_subset {S T : Finset (I × I)} (h : S ⊆ T) :
    covered S ⊆ covered T :=
  union_subset_union (image_subset_image h) (image_subset_image h)

lemma mem_covered {u : I} {S : Finset (I × I)} :
    u ∈ covered S ↔ ∃ w, (u, w) ∈ S ∨ (w, u) ∈ S := by
  simp only [covered, mem_union, mem_image, Prod.exists]
  constructor
  · rintro (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · exact ⟨b, Or.inl hab⟩
    · exact ⟨a, Or.inr hab⟩
  · rintro ⟨w, h | h⟩
    · exact Or.inl ⟨u, w, h, rfl⟩
    · exact Or.inr ⟨w, u, h, rfl⟩

lemma covered_card_le (S : Finset (I × I)) : (covered S).card ≤ 2 * S.card := by
  have h1 : (covered S).card ≤ (S.image Prod.fst).card + (S.image Prod.snd).card :=
    card_union_le _ _
  have h2 : (S.image Prod.fst).card ≤ S.card := card_image_le
  have h3 : (S.image Prod.snd).card ≤ S.card := card_image_le
  omega

end Covered

section PerfectMatchingDetection

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma zero_of_covered
    {d : ℕ} {m : Finset (I × I) → ℝ}
    (hnonneg : ∀ S : Finset (I × I), S.card ≤ d → ∀ u v, 0 ≤ m (insert (u, v) S))
    (hsymm : ∀ S : Finset (I × I), S.card ≤ d → ∀ u v, m (insert (u, v) S) = m (insert (v, u) S))
    (hsum : ∀ S : Finset (I × I), S.card ≤ d → ∀ u, ∑ v : I, m (insert (u, v) S) = m S)
    {S : Finset (I × I)} (hS : S.card ≤ d) {u x : I}
    (hu : u ∈ covered S) (hx : x ∉ covered S) :
    m (insert (x, u) S) = 0 := by
  have hmate : ∃ w ∈ covered S, m (insert (u, w) S) = m S := by
    obtain ⟨w, hw | hw⟩ := mem_covered.mp hu
    · exact ⟨w, mem_covered.mpr ⟨u, Or.inr hw⟩, by rw [insert_eq_of_mem hw]⟩
    · exact ⟨w, mem_covered.mpr ⟨u, Or.inl hw⟩, by rw [hsymm S hS u w, insert_eq_of_mem hw]⟩
  obtain ⟨w, hw_cov, huw⟩ := hmate
  have hxw : x ≠ w := fun h => hx (h ▸ hw_cov)
  have hsum' : m (insert (u, w) S) + ∑ v ∈ univ.erase w, m (insert (u, v) S) = m S := by
    rw [add_sum_erase univ (fun v => m (insert (u, v) S)) (mem_univ w), hsum S hS u]
  have herase : ∑ v ∈ univ.erase w, m (insert (u, v) S) = 0 := by linarith
  have hux : m (insert (u, x) S) = 0 :=
    (sum_eq_zero_iff_of_nonneg fun v _ => hnonneg S hS u v).mp herase x
      (mem_erase.mpr ⟨hxw, mem_univ x⟩)
  rw [hsymm S hS x u, hux]

private lemma exists_free_mate
    {d : ℕ} {m : Finset (I × I) → ℝ}
    (hzero : ∀ S : Finset (I × I), S.card ≤ d → ∀ x u,
      u ∈ covered S → x ∉ covered S → m (insert (x,u) S) = 0)
    (hdiag : ∀ S : Finset (I × I), S.card ≤ d → ∀ u, m (insert (u, u) S) = 0)
    (hsum : ∀ S : Finset (I × I), S.card ≤ d → ∀ u, ∑ v : I, m (insert (u, v) S) = m S)
    {S : Finset (I × I)} (hS : S.card ≤ d) (hmS : 0 < m S)
    {u : I} (hu : u ∉ covered S) :
    ∃ v : I, v ≠ u ∧ v ∉ covered S ∧ 0 < m (insert (u, v) S) := by
  have hpos : ∃ v : I, 0 < m (insert (u, v) S) := by
    by_contra hall
    push_neg at hall
    have hle : ∑ v : I, m (insert (u, v) S) ≤ 0 := sum_nonpos fun v _ => hall v
    rw [hsum S hS u] at hle
    linarith
  obtain ⟨v, hv⟩ := hpos
  have hvu : v ≠ u := by
    intro h
    subst h
    rw [hdiag S hS v] at hv
    linarith
  have hv_cov : v ∉ covered S := fun hcov => by
    have hz := hzero S hS u v hcov hu
    linarith
  exact ⟨v, hvu, hv_cov, hv⟩

private theorem odd_infeasible_of_zero
    {d : ℕ}
    (hcard : Fintype.card I = 2 * d + 1)
    (m : Finset (I × I) → ℝ)
    (hm_empty : m ∅ = 1)
    (hzero : ∀ S : Finset (I × I), S.card ≤ d → ∀ x u,
      u ∈ covered S → x ∉ covered S → m (insert (x,u) S) = 0)
    (hdiag : ∀ S : Finset (I × I), S.card ≤ d → ∀ u, m (insert (u, u) S) = 0)
    (hsum : ∀ S : Finset (I × I), S.card ≤ d → ∀ u, ∑ v : I, m (insert (u, v) S) = m S) :
    False := by
  have exists_uncovered : ∀ S : Finset (I × I), (covered S).card < Fintype.card I →
      ∃ u : I, u ∉ covered S := fun S hlt => by
    by_contra hall
    push_neg at hall
    have huniv : covered S = univ := eq_univ_iff_forall.mpr hall
    have := congrArg Finset.card huniv
    rw [card_univ] at this
    omega
  have hstep : ∀ k ≤ d, ∃ S : Finset (I × I), S.card = k ∧ (covered S).card = 2 * k ∧ 0 < m S := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, by simp, by simp, by linarith⟩
    | succ k ih =>
      intro hkd
      obtain ⟨S, hScard, hcov, hmS⟩ := ih (Nat.le_of_succ_le hkd)
      obtain ⟨u, hu⟩ := exists_uncovered S (by omega)
      obtain ⟨v, hvu, hv, hm_uv⟩ :=
        exists_free_mate hzero hdiag hsum (by omega : S.card ≤ d) hmS hu
      have huv_not_mem : (u, v) ∉ S := fun h => hu (mem_covered.mpr ⟨v, Or.inl h⟩)
      refine ⟨insert (u, v) S, ?_, ?_, hm_uv⟩
      · rw [card_insert_of_not_mem huv_not_mem, hScard]
      · rw [covered_insert,
            card_insert_of_not_mem (by simp [Ne.symm hvu, hu]),
            card_insert_of_not_mem hv, hcov]
        omega
  obtain ⟨S, hScard, hcov, hmS⟩ := hstep d le_rfl
  obtain ⟨u, hu⟩ := exists_uncovered S (by omega)
  obtain ⟨v, hvu, hv, _⟩ :=
    exists_free_mate hzero hdiag hsum (by omega : S.card ≤ d) hmS hu
  have hle : (insert u (insert v (covered S))).card ≤ Fintype.card I := card_le_univ _
  rw [card_insert_of_not_mem (by simp [Ne.symm hvu, hu]),
      card_insert_of_not_mem hv, hcov, hcard] at hle
  omega

/-- Positive conditioning at depth `d` detects the perfect matching obstruction on `2 * d + 1` vertices. -/
theorem odd_perfect_matching_infeasible
    {d : ℕ}
    (hcard : Fintype.card I = 2 * d + 1)
    (m : Finset (I × I) → ℝ)
    (hm_empty : m ∅ = 1)
    (hnonneg : ∀ S : Finset (I × I), S.card ≤ d → ∀ u v, 0 ≤ m (insert (u, v) S))
    (hsymm : ∀ S : Finset (I × I), S.card ≤ d → ∀ u v, m (insert (u, v) S) = m (insert (v, u) S))
    (hdiag : ∀ S : Finset (I × I), S.card ≤ d → ∀ u, m (insert (u, u) S) = 0)
    (hsum : ∀ S : Finset (I × I), S.card ≤ d → ∀ u, ∑ v : I, m (insert (u, v) S) = m S) :
    False := by
  apply odd_infeasible_of_zero hcard m hm_empty
    (fun S hS x u hu hx => zero_of_covered hnonneg hsymm hsum hS hu hx)
    hdiag hsum

/-- A PSD moment functional also detects the odd perfect-matching obstruction. -/
theorem odd_psd_infeasible {k t : ℕ}
    (hcard : Fintype.card I = 2*k + 1) (hk : 1 ≤ k) (ht : 2 ≤ t)
    (hsize : k+1 ≤ 2*t) {m : Finset (I × I) → ℝ} (hm : m ∅ = 1)
    (hpsd : Localizing.PSD t m)
    (hsymm : ∀ S : Finset (I × I), S.card ≤ 1 → ∀ u v,
      m (insert (u,v) S) = m (insert (v,u) S))
    (hdiag : ∀ S : Finset (I × I), S.card ≤ k → ∀ u,
      m (insert (u,u) S) = 0)
    (hsum : ∀ S : Finset (I × I), S.card ≤ k → ∀ u,
      ∑ v, m (insert (u,v) S) = m S) : False := by
  have hnonneg : ∀ S : Finset (I × I), S.card ≤ 1 → ∀ u v,
      0 ≤ m (insert (u,v) S) := by
    intro S hS u v
    exact Localizing.psd_nonneg hpsd
      ((card_insert_le (u,v) S).trans (by omega))
  have hsum_one : ∀ S : Finset (I × I), S.card ≤ 1 → ∀ u,
      ∑ v, m (insert (u,v) S) = m S :=
    fun S hS u => hsum S (hS.trans hk) u
  have hzero : ∀ S : Finset (I × I), S.card ≤ k → ∀ x u,
      u ∈ covered S → x ∉ covered S → m (insert (x,u) S) = 0 := by
    intro S hS x u hu hx
    obtain ⟨e,heS,hue⟩ : ∃ e ∈ S, u ∈ covered {e} := by
      obtain ⟨w,hw | hw⟩ := mem_covered.mp hu
      · exact ⟨(u,w),hw,mem_covered.mpr ⟨w,Or.inl (by simp)⟩⟩
      · exact ⟨(w,u),hw,mem_covered.mpr ⟨w,Or.inr (by simp)⟩⟩
    have he_sub : ({e} : Finset (I × I)) ⊆ S := singleton_subset_iff.mpr heS
    have hxe : x ∉ covered ({e} : Finset (I × I)) :=
      fun h => hx (covered_subset he_sub h)
    have hz : m (insert (x,u) ({e} : Finset (I × I))) = 0 :=
      zero_of_covered hnonneg hsymm hsum_one (by simp) hue hxe
    apply hpsd.zero_superset
    · calc
        (insert (x,u) ({e} : Finset (I × I))).card ≤ ({e} : Finset (I × I)).card + 1 :=
          card_insert_le _ _
        _ ≤ 2 := by simp
        _ ≤ t := ht
    · exact hz
    · intro z hzmem
      rcases mem_insert.mp hzmem with rfl | hzmem
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (he_sub hzmem)
    · calc
        (insert (x,u) S).card ≤ S.card + 1 := card_insert_le _ _
        _ ≤ k + 1 := Nat.add_le_add_right hS 1
        _ ≤ 2*t := hsize
  exact odd_infeasible_of_zero hcard m hm hzero hdiag hsum

end PerfectMatchingDetection

section Constructions

variable {I : Type*}

private def shareEndpoint (p q : I × I) : Prop :=
  p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2

private def sameUndirected (p q : I × I) : Prop :=
  p = q ∨ p = (q.2, q.1)

/-- A set of ordered pairs with no loops and no two different undirected edges at one vertex. -/
def IsMatching (S : Finset (I × I)) : Prop :=
  (∀ p ∈ S, p.1 ≠ p.2) ∧
  (∀ p ∈ S, ∀ q ∈ S, shareEndpoint p q → sameUndirected p q)

lemma isMatching_empty : IsMatching (∅ : Finset (I × I)) :=
  ⟨fun _ h => absurd h (not_mem_empty _), fun _ h => absurd h (not_mem_empty _)⟩

lemma isMatching_subset {S T : Finset (I × I)} (hST : S ⊆ T) (hT : IsMatching T) :
    IsMatching S :=
  ⟨fun p hp => hT.1 p (hST hp), fun p hp q hq => hT.2 p (hST hp) q (hST hq)⟩

private lemma shareEndpoint_swap_left (u v : I) (q : I × I) :
    shareEndpoint (u, v) q ↔ shareEndpoint (v, u) q := by
  simp only [shareEndpoint]; tauto

private lemma shareEndpoint_swap_right (p : I × I) (u v : I) :
    shareEndpoint p (u, v) ↔ shareEndpoint p (v, u) := by
  simp only [shareEndpoint]; tauto

private lemma sameUndirected_swap_left (u v : I) (q : I × I) :
    sameUndirected (u, v) q ↔ sameUndirected (v, u) q := by
  rcases q with ⟨a, b⟩
  simp only [sameUndirected, Prod.mk.injEq]
  tauto

private lemma sameUndirected_swap_right (p : I × I) (u v : I) :
    sameUndirected p (u, v) ↔ sameUndirected p (v, u) := by
  rcases p with ⟨a, b⟩
  simp only [sameUndirected, Prod.mk.injEq]
  tauto

variable [DecidableEq I]

private instance (S : Finset (I × I)) : Decidable (IsMatching S) := by
  unfold IsMatching shareEndpoint sameUndirected
  infer_instance

lemma isMatching_insert_diag (u : I) (S : Finset (I × I)) :
    ¬ IsMatching (insert (u, u) S) := fun h =>
  h.1 (u, u) (mem_insert_self _ _) rfl

private lemma isMatching_insert_swap_imp (u v : I) (S : Finset (I × I))
    (h : IsMatching (insert (u, v) S)) : IsMatching (insert (v, u) S) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | hpS
    · exact Ne.symm (h.1 (u, v) (mem_insert_self _ _))
    · exact h.1 p (mem_insert_of_mem hpS)
  · intro p hp q hq hsh
    rcases mem_insert.mp hp with rfl | hpS <;> rcases mem_insert.mp hq with rfl | hqS
    · exact Or.inl rfl
    · exact (sameUndirected_swap_left u v q).mp
        (h.2 (u, v) (mem_insert_self _ _) q (mem_insert_of_mem hqS)
          ((shareEndpoint_swap_left u v q).mpr hsh))
    · exact (sameUndirected_swap_right p u v).mp
        (h.2 p (mem_insert_of_mem hpS) (u, v) (mem_insert_self _ _)
          ((shareEndpoint_swap_right p u v).mpr hsh))
    · exact h.2 p (mem_insert_of_mem hpS) q (mem_insert_of_mem hqS) hsh

private lemma isMatching_insert_swap (u v : I) (S : Finset (I × I)) :
    IsMatching (insert (u, v) S) ↔ IsMatching (insert (v, u) S) :=
  ⟨isMatching_insert_swap_imp u v S, isMatching_insert_swap_imp v u S⟩

lemma isMatching_insert_free {S : Finset (I × I)} (hS : IsMatching S)
    {u v : I} (huv : u ≠ v) (hu : u ∉ covered S) (hv : v ∉ covered S) :
    IsMatching (insert (u, v) S) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | hpS
    · exact huv
    · exact hS.1 p hpS
  · intro p hp q hq hsh
    rcases mem_insert.mp hp with rfl | hpS <;> rcases mem_insert.mp hq with rfl | hqS
    · exact Or.inl rfl
    · exfalso
      rcases q with ⟨a, b⟩
      rcases hsh with rfl | rfl | rfl | rfl
      · exact hu (mem_covered.mpr ⟨b, Or.inl hqS⟩)
      · exact hu (mem_covered.mpr ⟨a, Or.inr hqS⟩)
      · exact hv (mem_covered.mpr ⟨b, Or.inl hqS⟩)
      · exact hv (mem_covered.mpr ⟨a, Or.inr hqS⟩)
    · exfalso
      rcases p with ⟨a, b⟩
      rcases hsh with rfl | rfl | rfl | rfl
      · exact hu (mem_covered.mpr ⟨b, Or.inl hpS⟩)
      · exact hv (mem_covered.mpr ⟨b, Or.inl hpS⟩)
      · exact hu (mem_covered.mpr ⟨a, Or.inr hpS⟩)
      · exact hv (mem_covered.mpr ⟨a, Or.inr hpS⟩)
    · exact hS.2 p hpS q hqS hsh

lemma not_isMatching_insert_free_covered {S : Finset (I × I)}
    {u v : I} (hu : u ∉ covered S) (hv : v ∈ covered S) :
    ¬ IsMatching (insert (u, v) S) := by
  intro hM
  obtain ⟨w, hw | hw⟩ := mem_covered.mp hv
  · have hsame := hM.2 (u, v) (mem_insert_self _ _) (v, w) (mem_insert_of_mem hw)
      (Or.inr (Or.inr (Or.inl rfl)))
    rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
    · exact hu (h.1 ▸ hv)
    · exact hu (h.1 ▸ mem_covered.mpr ⟨v, Or.inr hw⟩)
  · have hsame := hM.2 (u, v) (mem_insert_self _ _) (w, v) (mem_insert_of_mem hw)
      (Or.inr (Or.inr (Or.inr rfl)))
    rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
    · exact hu (h.1 ▸ mem_covered.mpr ⟨v, Or.inl hw⟩)
    · exact hu (h.1 ▸ hv)

lemma covered_unique_mate {S : Finset (I × I)} (hS : IsMatching S)
    {u : I} (hu : u ∈ covered S) :
    ∃ w ∈ covered S,
      IsMatching (insert (u, w) S) ∧
      covered (insert (u, w) S) = covered S ∧
      ∀ v : I, v ≠ w → ¬ IsMatching (insert (u, v) S) := by
  obtain ⟨w, hw | hw⟩ := mem_covered.mp hu
  · refine ⟨w, mem_covered.mpr ⟨u, Or.inr hw⟩, ?_, ?_, ?_⟩
    · rwa [insert_eq_of_mem hw]
    · rw [insert_eq_of_mem hw]
    · intro v hvw hM
      have hne : u ≠ w := hS.1 (u, w) hw
      have hsame := hM.2 (u, v) (mem_insert_self _ _) (u, w) (mem_insert_of_mem hw) (Or.inl rfl)
      rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
      · exact hvw h.2
      · exact hne h.1
  · refine ⟨w, mem_covered.mpr ⟨u, Or.inl hw⟩, ?_, ?_, ?_⟩
    · rw [isMatching_insert_swap, insert_eq_of_mem hw]
      exact hS
    · rw [covered_insert_swap, insert_eq_of_mem hw]
    · intro v hvw hM
      have hne : w ≠ u := hS.1 (w, u) hw
      have hsame := hM.2 (u, v) (mem_insert_self _ _) (w, u) (mem_insert_of_mem hw)
        (Or.inr (Or.inl rfl))
      rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
      · exact hne h.1.symm
      · exact hvw h.2

lemma covered_card_even : ∀ S : Finset (I × I), IsMatching S → 2 ∣ (covered S).card := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert p S hp ih =>
    intro hM
    have hMS : IsMatching S := isMatching_subset (subset_insert p S) hM
    rcases p with ⟨a, b⟩
    have hab : a ≠ b := hM.1 (a, b) (mem_insert_self _ _)
    by_cases hba : (b, a) ∈ S
    · rw [covered_insert_swap, insert_eq_of_mem hba]
      exact ih hMS
    · have ha : a ∉ covered S := by
        intro ha
        obtain ⟨w, hw | hw⟩ := mem_covered.mp ha
        · have hsame := hM.2 (a, b) (mem_insert_self _ _) (a, w) (mem_insert_of_mem hw) (Or.inl rfl)
          rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
          · exact hp (h.2 ▸ hw)
          · exact hab h.2.symm
        · have hsame := hM.2 (a, b) (mem_insert_self _ _) (w, a) (mem_insert_of_mem hw)
            (Or.inr (Or.inl rfl))
          rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
          · exact hab h.2.symm
          · exact hba (h.2 ▸ hw)
      have hb : b ∉ covered S := by
        intro hb
        obtain ⟨w, hw | hw⟩ := mem_covered.mp hb
        · have hsame := hM.2 (a, b) (mem_insert_self _ _) (b, w) (mem_insert_of_mem hw)
            (Or.inr (Or.inr (Or.inl rfl)))
          rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
          · exact hab h.1
          · exact hba (h.1 ▸ hw)
        · have hsame := hM.2 (a, b) (mem_insert_self _ _) (w, b) (mem_insert_of_mem hw)
            (Or.inr (Or.inr (Or.inr rfl)))
          rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
          · exact hp (h.1 ▸ hw)
          · exact hab h.1
      rw [covered_insert,
          card_insert_of_not_mem (by simp [hab, ha]),
          card_insert_of_not_mem hb]
      obtain ⟨k, hk⟩ := ih hMS
      exact ⟨k + 1, by omega⟩

/-- The recursive weight for a matching of `r` undirected edges on `2 * d + 1` vertices. -/
noncomputable def matchingWeight (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => matchingWeight d r / (2 * ((d - r : ℕ) : ℝ))

private lemma matchingWeight_nonneg (d : ℕ) : ∀ r : ℕ, 0 ≤ matchingWeight d r
  | 0 => by simp [matchingWeight]
  | r + 1 => div_nonneg (matchingWeight_nonneg d r) (by positivity)

private lemma two_mul_sub_mul_matchingWeight {d r : ℕ} (hr : r < d) :
    ((2 * (d - r) : ℕ) : ℝ) * matchingWeight d (r + 1) = matchingWeight d r := by
  have hpos : (0 : ℝ) < ((d - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr)
  have hne : (2 * ((d - r : ℕ) : ℝ)) ≠ 0 := by linarith
  simp only [matchingWeight, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_div_cancel₀ _ hne

/-- Pseudo-moment that obeys all positive conditioning equations below depth `d`. -/
noncomputable def tightMoment (d : ℕ) (S : Finset (I × I)) : ℝ :=
  if IsMatching S then matchingWeight d ((covered S).card / 2) else 0

theorem tightMoment_invalid (d : ℕ) (S : Finset (I × I)) (h : ¬IsMatching S) :
    tightMoment d S = 0 := if_neg h

theorem tightMoment_nonneg (d : ℕ) (S : Finset (I × I)) :
    0 ≤ tightMoment d S := by
  unfold tightMoment
  split
  · exact matchingWeight_nonneg d _
  · exact le_rfl

theorem tightMoment_swap (d : ℕ) (S : Finset (I × I)) (u v : I) :
    tightMoment d (insert (u,v) S) = tightMoment d (insert (v,u) S) := by
  simp only [tightMoment,isMatching_insert_swap,covered_insert_swap]

theorem tightMoment_loop (d : ℕ) (S : Finset (I × I)) (u : I) :
    tightMoment d (insert (u,u) S) = 0 :=
  tightMoment_invalid _ _ (isMatching_insert_diag _ _)

@[simp] theorem tightMoment_normalized (d : ℕ) :
    tightMoment (I := I) d ∅ = 1 := by
  simp [tightMoment,isMatching_empty,matchingWeight]

theorem matching_perm (σ : Equiv.Perm I) (S : Finset (I × I))
    (h : IsMatching S) : IsMatching (S.image (σ.prodCongr σ)) := by
  constructor
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact fun he => h.1 x hx (σ.injective he)
  · intro p hp q hq he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    have hxy : shareEndpoint x y := by
      simpa [shareEndpoint] using he
    rcases h.2 x hx y hy hxy with hxy | hxy
    · exact Or.inl (congrArg (σ.prodCongr σ) hxy)
    · exact Or.inr (congrArg (σ.prodCongr σ) hxy)

/-- The matching functional is invariant for each permutation of the vertices. -/
theorem tightMoment_perm (d : ℕ) (σ : Equiv.Perm I) (S : Finset (I × I)) :
    tightMoment d (S.image (σ.prodCongr σ)) = tightMoment d S := by
  have he : IsMatching (S.image (σ.prodCongr σ)) ↔ IsMatching S := by
    refine ⟨fun h => ?_,matching_perm σ S⟩
    have h' := matching_perm σ.symm _ h
    rw [image_image,show σ.symm.prodCongr σ.symm ∘ σ.prodCongr σ = id by
      funext x; cases x; simp,image_id] at h'
    exact h'
  have hc : covered (S.image (σ.prodCongr σ)) = (covered S).image σ := by
    simp only [covered,image_union,image_image]
    rfl
  simp only [tightMoment,he,hc,card_image_of_injective _ σ.injective]

/-- A row sums to the test mass if its vertex is covered or more than one vertex remains. -/
theorem tightMoment_row_sum_of_covered [Fintype I] {d : ℕ} (hcard : Fintype.card I = 2*d+1)
    (S : Finset (I × I)) (u : I)
    (hS : u ∈ covered S ∨ (covered S).card < 2*d) :
    ∑ v : I, tightMoment d (insert (u,v) S) = tightMoment d S := by
    by_cases hM : IsMatching S
    · by_cases hu : u ∈ covered S
      · obtain ⟨w, _, hMw, hcovw, hother⟩ := covered_unique_mate hM hu
        rw [← add_sum_erase univ (fun v => tightMoment d (insert (u, v) S)) (mem_univ w)]
        have hzero : ∑ v ∈ univ.erase w, tightMoment d (insert (u, v) S) = 0 :=
          sum_eq_zero fun v hv => by simp [tightMoment, hother v (mem_erase.mp hv).1]
        rw [hzero, add_zero]
        simp [tightMoment, hM, hMw, hcovw]
      · obtain ⟨r, hr⟩ := covered_card_even S hM
        have hrd : r < d := by
          have := hS.resolve_left hu
          omega
        have hsum_split :
            ∑ v : I, tightMoment d (insert (u, v) S) =
            ∑ v ∈ (insert u (covered S))ᶜ, matchingWeight d (r + 1) := by
          rw [← sum_subset (subset_univ (insert u (covered S))ᶜ)]
          · refine sum_congr rfl fun v hv => ?_
            have hv' : v ≠ u ∧ v ∉ covered S := by simpa [mem_compl, mem_insert] using hv
            have hMuv : IsMatching (insert (u, v) S) :=
              isMatching_insert_free hM (Ne.symm hv'.1) hu hv'.2
            have hcov_uv : (covered (insert (u, v) S)).card = 2 * (r + 1) := by
              rw [covered_insert,
                  card_insert_of_not_mem (by simp [Ne.symm hv'.1, hu]),
                  card_insert_of_not_mem hv'.2, hr]
              omega
            simp [tightMoment, hMuv, hcov_uv]
          · intro v _ hv
            by_cases hvu : v = u
            · subst hvu
              simp [tightMoment, isMatching_insert_diag]
            · have hv_cov : v ∈ covered S := by
                by_contra hnot
                exact hv (by simp [mem_compl, mem_insert, hvu, hnot])
              simp [tightMoment, not_isMatching_insert_free_covered hu hv_cov]
        have hcompl_card : ((insert u (covered S))ᶜ).card = 2 * (d - r) := by
          rw [card_compl, card_insert_of_not_mem hu, hr, hcard]
          omega
        rw [hsum_split, sum_const, hcompl_card, nsmul_eq_mul, two_mul_sub_mul_matchingWeight hrd]
        simp [tightMoment, hM, hr]
    · have hzero : ∑ v : I, tightMoment d (insert (u, v) S) = 0 :=
        sum_eq_zero fun v _ => by
          have hnot : ¬ IsMatching (insert (u, v) S) :=
            fun h => hM (isMatching_subset (subset_insert _ _) h)
          simp [tightMoment, hnot]
      rw [hzero]
      simp [tightMoment, hM]

/-- Each free vertex has total conditional weight one relative to the current moment. -/
theorem tightMoment_row [Fintype I] {d : ℕ} (hcard : Fintype.card I = 2*d+1)
    (S : Finset (I × I)) (hS : S.card < d) (u : I) :
    ∑ v : I, tightMoment d (insert (u,v) S) = tightMoment d S :=
  tightMoment_row_sum_of_covered hcard S u (.inr (by have := covered_card_le S; omega))

/-- Below depth `d`, positive conditioning does not detect the perfect matching obstruction. -/
theorem odd_perfect_matching_tight
    [Fintype I] {d : ℕ}
    (hcard : Fintype.card I = 2 * d + 1) :
    ∃ m : Finset (I × I) → ℝ,
      m ∅ = 1 ∧
      (∀ S : Finset (I × I), S.card < d → ∀ u v, 0 ≤ m (insert (u, v) S)) ∧
      (∀ S : Finset (I × I), S.card < d → ∀ u v, m (insert (u, v) S) = m (insert (v, u) S)) ∧
      (∀ S : Finset (I × I), S.card < d → ∀ u, m (insert (u, u) S) = 0) ∧
      (∀ S : Finset (I × I), S.card < d → ∀ u, ∑ v : I, m (insert (u, v) S) = m S) := by
  exact ⟨tightMoment d,tightMoment_normalized d,fun _ _ _ _ => tightMoment_nonneg d _,
    fun S _ => tightMoment_swap d S,fun S _ => tightMoment_loop d S,tightMoment_row hcard⟩

/-- At `d = 0`, zero diagonals give the odd-set inequality for one vertex. -/
theorem odd_partial_matching_zero
    [Fintype I]
    (hcard : Fintype.card I = 1)
    (m : Finset (I × I) → ℝ)
    (hdiag : ∀ u : I, m {(u, u)} = 0) :
    ∑ u : I, ∑ v : I, m {(u, v)} ≤ 0 := by
  have heq : ∀ u v : I, v = u := fun u v => by
    by_contra hne
    have h2 : ({v, u} : Finset I).card ≤ Fintype.card I := card_le_univ _
    rw [card_pair hne, hcard] at h2
    omega
  have hzero : ∀ u v : I, m {(u, v)} = 0 := fun u v => by
    rw [heq u v]
    exact hdiag u
  simp [hzero]

/-- Moment with nonzero values only on empty and single-edge matchings. -/
noncomputable def partialMoment (d : ℕ) (S : Finset (I × I)) : ℝ :=
  if IsMatching S ∧ (covered S).card ≤ 2 then matchingWeight d ((covered S).card / 2) else 0

/-- For each `d ≥ 1`, all positive tests can hold while the odd-set inequality fails. -/
theorem odd_partial_matching_counterexample
    [Fintype I] {d : ℕ}
    (hd : 1 ≤ d)
    (hcard : Fintype.card I = 2 * d + 1) :
    ∃ m : Finset (I × I) → ℝ,
      m ∅ = 1 ∧
      (∀ S : Finset (I × I), ∀ u v, 0 ≤ m (insert (u, v) S)) ∧
      (∀ S : Finset (I × I), ∀ u v, m (insert (u, v) S) = m (insert (v, u) S)) ∧
      (∀ S : Finset (I × I), ∀ u, m (insert (u, u) S) = 0) ∧
      (∀ S : Finset (I × I), ∀ u, ∑ v : I, m (insert (u, v) S) ≤ m S) ∧
      ∑ u : I, ∑ v : I, m {(u, v)} = (2 * d + 1 : ℝ) := by
  have hrow_empty : ∀ u : I, ∑ v : I, partialMoment d {(u, v)} = 1 := by
    intro u
    have hsplit :
        ∑ v : I, partialMoment d {(u, v)} =
        ∑ v ∈ ({u} : Finset I)ᶜ, matchingWeight d 1 := by
      rw [← sum_subset (subset_univ ({u} : Finset I)ᶜ)]
      · refine sum_congr rfl fun v hv => ?_
        have hvu : v ≠ u := by simpa [mem_compl, mem_singleton] using hv
        have hMuv : IsMatching (insert (u, v) (∅ : Finset (I × I))) :=
          isMatching_insert_free isMatching_empty (Ne.symm hvu) (by simp) (by simp)
        have hcov_uv : (covered (insert (u, v) (∅ : Finset (I × I)))).card = 2 := by
          rw [covered_insert, covered_empty,
              card_insert_of_not_mem (by simp [Ne.symm hvu]), card_insert_of_not_mem (by simp)]
          simp
        change partialMoment d (insert (u, v) (∅ : Finset (I × I))) = matchingWeight d 1
        rw [partialMoment, if_pos ⟨hMuv, by omega⟩, hcov_uv]
      · intro v _ hv
        have hvu : v = u := by simpa [mem_compl, mem_singleton] using hv
        subst hvu
        change partialMoment d (insert (v, v) (∅ : Finset (I × I))) = 0
        rw [partialMoment, if_neg (fun h => isMatching_insert_diag v ∅ h.1)]
    have hcompl_card : (({u} : Finset I)ᶜ).card = 2 * (d - 0) := by
      rw [card_compl, card_singleton, hcard]
      omega
    rw [hsplit, sum_const, hcompl_card, nsmul_eq_mul,
        two_mul_sub_mul_matchingWeight (by omega : 0 < d)]
    simp [matchingWeight]
  refine ⟨partialMoment d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [partialMoment, isMatching_empty, matchingWeight]
  · intro S u v
    unfold partialMoment
    split_ifs
    · exact matchingWeight_nonneg d _
    · exact le_rfl
  · intro S u v
    simp only [partialMoment, isMatching_insert_swap, covered_insert_swap]
  · intro S u
    simp [partialMoment, isMatching_insert_diag]
  · intro S u
    by_cases hvalid : IsMatching S ∧ (covered S).card ≤ 2
    · obtain ⟨hM, hle2⟩ := hvalid
      by_cases hu : u ∈ covered S
      · obtain ⟨w, _, hMw, hcovw, hother⟩ := covered_unique_mate hM hu
        rw [← add_sum_erase univ (fun v => partialMoment d (insert (u, v) S)) (mem_univ w)]
        have hzero : ∑ v ∈ univ.erase w, partialMoment d (insert (u, v) S) = 0 :=
          sum_eq_zero fun v hv => by simp [partialMoment, hother v (mem_erase.mp hv).1]
        rw [hzero, add_zero]
        simp [partialMoment, hM, hMw, hcovw, hle2]
      · obtain ⟨r, hr⟩ := covered_card_even S hM
        by_cases hr0 : r = 0
        · have hSempty : S = ∅ := eq_empty_iff_forall_not_mem.mpr fun p hp => by
            have hp1 : p.1 ∈ covered S := mem_covered.mpr ⟨p.2, Or.inl hp⟩
            have hpos : 0 < (covered S).card := card_pos.mpr ⟨p.1, hp1⟩
            omega
          subst hSempty
          have h1 := hrow_empty u
          simpa [partialMoment, isMatching_empty, matchingWeight] using le_of_eq h1
        · have hzero : ∑ v : I, partialMoment d (insert (u, v) S) = 0 :=
            sum_eq_zero fun v _ => by
              by_cases hv : v = u ∨ v ∈ covered S
              · rcases hv with rfl | hv_cov
                · simp [partialMoment, isMatching_insert_diag]
                · simp [partialMoment, not_isMatching_insert_free_covered hu hv_cov]
              · push_neg at hv
                have hgt : ¬ (covered (insert (u, v) S)).card ≤ 2 := by
                  rw [covered_insert,
                      card_insert_of_not_mem (by simp [Ne.symm hv.1, hu]),
                      card_insert_of_not_mem hv.2, hr]
                  omega
                simp [partialMoment, hgt]
          rw [hzero]
          simp only [partialMoment, hM, hle2, and_self, ↓reduceIte]
          exact matchingWeight_nonneg d _
    · have hzero : ∑ v : I, partialMoment d (insert (u, v) S) = 0 :=
        sum_eq_zero fun v _ => by
          have hnot : ¬ (IsMatching (insert (u, v) S) ∧ (covered (insert (u, v) S)).card ≤ 2) := by
            intro ⟨hM', hle'⟩
            exact hvalid ⟨isMatching_subset (subset_insert _ _) hM',
              le_trans (card_le_card (covered_subset (subset_insert _ _))) hle'⟩
          simp [partialMoment, hnot]
      rw [hzero]
      simp [partialMoment, hvalid]
  · simp [hrow_empty, hcard]

end Constructions

#print axioms odd_perfect_matching_infeasible
#print axioms odd_psd_infeasible
#print axioms tightMoment_perm
#print axioms tightMoment_row
#print axioms odd_perfect_matching_tight
#print axioms odd_partial_matching_zero
#print axioms odd_partial_matching_counterexample

end OddConditioning
