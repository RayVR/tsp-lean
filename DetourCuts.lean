import PrismDetour

/-!
Cut inequality for the matched-pair detour.
-/

namespace PrismDetour

open Finset SelectedCutTours

private theorem one_le_crossing_of_ne {V : Type*} (f : V → Bool) {a z : V} (l : List V)
    (hne : f a ≠ f z) : 1 ≤ SelectedCutTours.crossing f a l z := by
  induction l generalizing a with
  | nil =>
    cases ha : f a <;> cases hz : f z <;> simp_all [SelectedCutTours.crossing]
  | cons b l ih =>
    by_cases hab : f a = f b
    · have hbz : f b ≠ f z := by simpa [hab] using hne
      have h := ih hbz
      simp only [SelectedCutTours.crossing]
      omega
    · cases ha : f a <;> cases hb : f b <;> simp_all [SelectedCutTours.crossing]

private theorem crossing_append_cons {V : Type*} (f : V → Bool) (a v z : V) (l₁ l₂ : List V) :
    SelectedCutTours.crossing f a (l₁ ++ v :: l₂) z =
      SelectedCutTours.crossing f a l₁ v + SelectedCutTours.crossing f v l₂ z := by
  induction l₁ generalizing a with
  | nil =>
    simp [SelectedCutTours.crossing]
  | cons b l₁ ih =>
    simp [SelectedCutTours.crossing, ih b, Nat.add_assoc]

private theorem two_le_crossing_of_mem {V : Type*} (f : V → Bool) {a z v : V} {l : List V}
    (hv : v ∈ l) (hav : f a ≠ f v) (hvz : f v ≠ f z) :
    2 ≤ SelectedCutTours.crossing f a l z := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
  rw [crossing_append_cons]
  have h₁ := one_le_crossing_of_ne f l₁ hav
  have h₂ := one_le_crossing_of_ne f l₂ hvz
  omega

private theorem exists_up_down_of_connected {I : Type} [Fintype I]
    (σ : Equiv.Perm I) (hc : Connected σ) (s : I → Bool) (hs : ∃ a b, s a ≠ s b) :
    ∃ i₁ i₂ : I, s i₁ ≠ s (σ i₁) ∧ s i₂ ≠ s (σ i₂) ∧ i₁ ≠ i₂ := by
  have hex : ∃ i : I, s i ≠ s (σ i) := by
    by_contra hall
    push_neg at hall
    obtain ⟨a, b, hab⟩ := hs
    exact hab (hc s (fun i => (hall i).symm) a b)
  let up : I → ℤ := fun i => if !s i && s (σ i) then 1 else 0
  let dn : I → ℤ := fun i => if s i && !s (σ i) then 1 else 0
  have hdiff : ∑ i : I, up i = ∑ i : I, dn i := by
    have hpt : ∀ i : I,
        up i - dn i = (if s (σ i) then (1 : ℤ) else 0) - (if s i then 1 else 0) := by
      intro i
      cases h1 : s i <;> cases h2 : s (σ i) <;> simp [up, dn, h1, h2]
    have hsum : ∑ i : I, (up i - dn i) = 0 := by
      calc ∑ i : I, (up i - dn i)
          = ∑ i : I, ((if s (σ i) then (1 : ℤ) else 0) - (if s i then 1 else 0)) :=
              Finset.sum_congr rfl fun i _ => hpt i
        _ = (∑ i : I, if s (σ i) then (1 : ℤ) else 0) - (∑ i : I, if s i then 1 else 0) :=
              Finset.sum_sub_distrib
        _ = 0 := by
              rw [Equiv.sum_comp σ (fun i => if s i then (1 : ℤ) else 0), sub_self]
    rw [Finset.sum_sub_distrib] at hsum
    exact sub_eq_zero.mp hsum
  have hup_nonneg : ∀ i : I, 0 ≤ up i := fun i => by dsimp [up]; split_ifs <;> norm_num
  have hdn_nonneg : ∀ i : I, 0 ≤ dn i := fun i => by dsimp [dn]; split_ifs <;> norm_num
  obtain ⟨i₀, hi₀⟩ := hex
  cases h0 : s i₀ <;> cases h1 : s (σ i₀)
  · exact (hi₀ (h0.trans h1.symm)).elim
  · have hpos : (0 : ℤ) < ∑ i : I, dn i := by
      rw [← hdiff]
      have hle : up i₀ ≤ ∑ i : I, up i :=
        Finset.single_le_sum (fun i _ => hup_nonneg i) (Finset.mem_univ i₀)
      have hui : up i₀ = 1 := by simp [up, h0, h1]
      omega
    obtain ⟨i₂, _, hi₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
    have h2 : s i₂ = true ∧ s (σ i₂) = false := by
      dsimp [dn] at hi₂
      cases h2a : s i₂ <;> cases h2b : s (σ i₂) <;> simp_all
    refine ⟨i₀, i₂, hi₀, by simp [h2.1, h2.2], ?_⟩
    intro heq
    subst heq
    simp [h0] at h2
  · have hpos : (0 : ℤ) < ∑ i : I, up i := by
      rw [hdiff]
      have hle : dn i₀ ≤ ∑ i : I, dn i :=
        Finset.single_le_sum (fun i _ => hdn_nonneg i) (Finset.mem_univ i₀)
      have hdi : dn i₀ = 1 := by simp [dn, h0, h1]
      omega
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
    have h2 : s i₁ = false ∧ s (σ i₁) = true := by
      dsimp [up] at hi₁
      cases h2a : s i₁ <;> cases h2b : s (σ i₁) <;> simp_all
    refine ⟨i₁, i₀, by simp [h2.1, h2.2], hi₀, ?_⟩
    intro heq
    subst heq
    simp [h0] at h2
  · exact (hi₀ (h0.trans h1.symm)).elim

/-- If a cut separates two cities, the weighted sum of crossings is a minimum of `2 * q`. -/
theorem detour_cut_bound {I : Type} [LinearOrder I] [Fintype I]
    (σ : Equiv.Perm I) (hc : Connected σ)
    (q : ℝ) (hq : 0 ≤ q)
    (w : I → I → ℝ) (hn : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hz : ∀ i, w i i = 0) (hr : ∀ i, ∑ j, w i j = q)
    (f : City I → Bool) (hf : ∃ a b, f a ≠ f b) :
    2 * q ≤
      ∑ i : I, ∑ j : I,
        w i j * (SelectedCutTours.crossing f (anchor i) (interior i j) (anchor (σ i)) : ℝ) := by
  let _ := hq
  let term : I → I → ℝ := fun i j =>
    w i j * (SelectedCutTours.crossing f (anchor i) (interior i j) (anchor (σ i)) : ℝ)
  have hterm_nonneg : ∀ i j : I, 0 ≤ term i j := fun i j =>
    mul_nonneg (hn i j) (Nat.cast_nonneg _)
  have hrow_nonneg : ∀ i : I, 0 ≤ ∑ j : I, term i j := fun i =>
    Finset.sum_nonneg fun j _ => hterm_nonneg i j
  by_cases hanc : ∃ i₁ i₂ : I, f (anchor i₁) ≠ f (anchor i₂)
  · obtain ⟨i₁, i₂, h₁, h₂, hne⟩ :=
      exists_up_down_of_connected σ hc (fun i => f (anchor i)) hanc
    have hrow : ∀ i : I, f (anchor i) ≠ f (anchor (σ i)) → q ≤ ∑ j : I, term i j := by
      intro i hi
      rw [← hr i]
      refine Finset.sum_le_sum fun j _ => ?_
      have hc1 : (1 : ℝ) ≤
          (SelectedCutTours.crossing f (anchor i) (interior i j) (anchor (σ i)) : ℝ) := by
        exact_mod_cast one_le_crossing_of_ne f (interior i j) hi
      calc w i j = w i j * 1 := (mul_one _).symm
        _ ≤ term i j := mul_le_mul_of_nonneg_left hc1 (hn i j)
    have hpair : ∑ i ∈ ({i₁, i₂} : Finset I), ∑ j : I, term i j ≤
        ∑ i : I, ∑ j : I, term i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hrow_nonneg i
    rw [Finset.sum_pair hne] at hpair
    linarith [hrow i₁ h₁, hrow i₂ h₂]
  · push_neg at hanc
    obtain ⟨a, b, hab⟩ := hf
    have hdiff_v : ∃ v : City I, ∀ k : I, f (anchor k) ≠ f v := by
      by_cases ha : f (anchor a.1.1) = f a
      · refine ⟨b, fun k => ?_⟩
        rw [hanc k a.1.1, ha]
        exact hab
      · refine ⟨a, fun k => ?_⟩
        rw [hanc k a.1.1]
        exact ha
    obtain ⟨⟨⟨i, t⟩, flag⟩, hv⟩ := hdiff_v
    have htwo : ∀ a c : I, ((i, t), flag) ∈ interior a c → 2 * w a c ≤ term a c := by
      intro a c hmem
      have hc2 : (2 : ℝ) ≤
          (SelectedCutTours.crossing f (anchor a) (interior a c) (anchor (σ a)) : ℝ) := by
        exact_mod_cast two_le_crossing_of_mem f hmem (hv a) (hv (σ a)).symm
      calc 2 * w a c = w a c * 2 := mul_comm _ _
        _ ≤ term a c := mul_le_mul_of_nonneg_left hc2 (hn a c)
    fin_cases t
    · cases flag
      · exact (hv i rfl).elim
      · have hrow_i : 2 * q ≤ ∑ j : I, term i j := by
          rw [← hr i, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => htwo i j ?_
          simp [interior]
        exact le_trans hrow_i
          (Finset.single_le_sum (fun k _ => hrow_nonneg k) (Finset.mem_univ i))
    · have hrow_i : 2 * q ≤ ∑ j : I, term i j := by
        rw [← hr i, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => htwo i j ?_
        cases flag <;> simp [interior]
      exact le_trans hrow_i
        (Finset.single_le_sum (fun k _ => hrow_nonneg k) (Finset.mem_univ i))
    · have hsplit :
          ∑ a : I, ∑ c : I, term a c =
            (∑ c : I, term i c) + ∑ a ∈ Finset.univ.erase i, ∑ c : I, term a c :=
        (Finset.add_sum_erase Finset.univ (fun a => ∑ c : I, term a c) (Finset.mem_univ i)).symm
      have hgt : (∑ j : I, if i < j then 2 * w i j else 0) ≤ ∑ j : I, term i j := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i < j
        · rw [if_pos hij]
          refine htwo i j ?_
          cases flag <;> simp [interior, hij]
        · rw [if_neg hij]
          exact hterm_nonneg i j
      have hlt_erase :
          (∑ a ∈ Finset.univ.erase i, if a < i then 2 * w a i else 0) ≤
            ∑ a ∈ Finset.univ.erase i, ∑ c : I, term a c := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine le_trans ?_ (Finset.single_le_sum (fun c _ => hterm_nonneg a c) (Finset.mem_univ i))
        by_cases hai : a < i
        · rw [if_pos hai]
          refine htwo a i ?_
          cases flag <;> simp [interior, hai]
        · rw [if_neg hai]
          exact hterm_nonneg a i
      have hlt :
          (∑ j : I, if j < i then 2 * w j i else 0) =
            ∑ a ∈ Finset.univ.erase i, if a < i then 2 * w a i else 0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun a => if a < i then 2 * w a i else 0)
          (Finset.mem_univ i)]
        simp
      have hcomb :
          (∑ j : I, if i < j then 2 * w i j else 0) +
            (∑ j : I, if j < i then 2 * w j i else 0) = 2 * q := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ j : I,
            (if i < j then 2 * w i j else 0) + (if j < i then 2 * w j i else 0) = 2 * w i j := by
          intro j
          rcases lt_trichotomy i j with hij | rfl | hji
          · simp [hij, not_lt_of_gt hij]
          · simp [hz i]
          · simp [hji, not_lt_of_gt hji, hs i j]
        calc ∑ j : I, ((if i < j then 2 * w i j else 0) + (if j < i then 2 * w j i else 0))
            = ∑ j : I, 2 * w i j := Finset.sum_congr rfl fun j _ => hpt j
          _ = 2 * ∑ j : I, w i j := (Finset.mul_sum _ _ _).symm
          _ = 2 * q := by rw [hr i]
      change 2 * q ≤ ∑ a : I, ∑ c : I, term a c
      linarith

#print axioms detour_cut_bound

end PrismDetour
