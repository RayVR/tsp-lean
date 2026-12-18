import LeafSpacing

/-!
# Two adjacent cuts at the end of a tree

If the rounding error is small, there is no label between the two cuts.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {A R : Finset V} {q : V → ℕ} {D : V → V → ℕ}

omit [Fintype V] in
private theorem tiny_hits {S : Finset V} (h : S.card < 2) {a b c : V} (hab : a ≠ b) :
    contained S a b c = 0 := by
  rw [contained,if_neg]
  intro ht
  obtain ⟨ha,hb,_⟩ := hits_all.mp ht
  have hn : {a,b} ⊆ S := insert_subset ha (singleton_subset_iff.mpr hb)
  have hcard := card_le_card hn
  rw [card_pair hab] at hcard
  omega

theorem contained_proper (hu : TripleWeights U) {S : Finset V}
    (hne : S.Nonempty) (hp : 2 ≤ Sᶜ.card) :
    weigh U (contained S) ≤ (S.card : ℝ) - 1 := by
  by_cases hs : 2 ≤ S.card
  · linarith [weigh_contained hu (A := S) ⟨hs,hp⟩]
  have h := weigh_le_distinct (f := contained S) (g := 0) hu
    (fun _ _ _ hab _ _ => le_of_eq (tiny_hits (lt_of_not_ge hs) hab))
  rw [map_zero] at h
  exact h.trans (sub_nonneg.mpr (by exact_mod_cast card_pos.mpr hne))

omit [Fintype V] in
private theorem incompatible_inside {X : Finset V}
    (he : ∀ i j, Even (D i j + q i + q j))
    (hx : ∀ i ∈ X, ∀ j ∈ R \ X, ¬ 3 ∣ D i j + q i + q j)
    (hs : ∀ i j, D i j = D j i) (a b c : V) :
    contained R a b c ≤ contained X a b c + contained (R \ X) a b c +
      triError 3 q D a b c := by
  have hp := triError_nonneg 3 q D a b c
  by_cases ht : triError 3 q D a b c < 1
  · obtain ⟨h1,h2,h3⟩ := exact_triangle (by decide) he ht
    have same (i j : V) (hi : i ∈ R) (hj : j ∈ R) (hd : 3 ∣ D i j + q i + q j) :
        i ∈ X ↔ j ∈ X := by
      constructor
      · exact fun hi' => Classical.byContradiction fun hj' => hx i hi' j (mem_sdiff.mpr ⟨hj,hj'⟩) hd
      · rw [hs i j,add_right_comm] at hd
        exact fun hj' => Classical.byContradiction fun hi' => hx j hj' i (mem_sdiff.mpr ⟨hi,hi'⟩) hd
    by_cases hm : hits R a b c = 3
    · obtain ⟨ha,hb,hc⟩ := hits_all.mp hm
      have h1 := same a b ha hb h1
      have h2 := same a c ha hc h2
      by_cases h : a ∈ X <;> simp [contained,hits_all,ha,hb,hc,← h1,← h2,h] <;> linarith
    rw [contained,if_neg hm]
    unfold contained
    split_ifs <;> linarith
  unfold contained
  split_ifs <;> linarith

private theorem outside_residue (hu : TripleWeights U)
    (he : ∀ i j, Even (D i j + q i + q j))
    (hs : ∀ i j, D i j = D j i) (ha : large A) (hr : large R) (har : A ⊆ R)
    (hn : ∀ i ∈ A, 3 ∣ q i) (hd : ∀ i ∈ R \ A, ∀ j ∈ R, D i j = if j ∈ A then 1 else 0)
    (hb : weigh U (triError 3 q D) + spare U R < 1) :
    ∀ i ∈ R \ A, ¬ 3 ∣ q i := by
  let X := (R \ A).filter fun i => 3 ∣ q i
  intro i hi hq
  have hx : X.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hq⟩⟩
  have hxr : X ⊆ R := fun v hv => (mem_sdiff.mp (mem_filter.mp hv).1).1
  have ha' : A ⊆ R \ X := fun v hv => mem_sdiff.mpr ⟨har hv,fun h =>
    (mem_sdiff.mp (mem_filter.mp h).1).2 hv⟩
  have hl : large (R \ X) :=
    large_extend ha' ha (hr.2.trans (card_le_card (compl_subset_compl.mpr sdiff_subset)))
  have hic (u : V) (hu : u ∈ X) (v : V) (hv : v ∈ R \ X) :
      ¬ 3 ∣ D u v + q u + q v := by
    obtain ⟨hu',hqu⟩ := mem_filter.mp hu
    obtain ⟨hv',hxv⟩ := mem_sdiff.mp hv
    rw [hd _ hu' _ hv']
    split
    · rename_i hva
      have := hn _ hva
      omega
    rename_i hva
    have hnq : ¬3 ∣ q v := fun h => hxv (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv',hva⟩,h⟩)
    omega
  have h : weigh U (contained R) ≤ weigh U (contained X + contained (R \ X) +
      triError 3 q D) := weigh_le hu (incompatible_inside he hic hs)
  rw [map_add,map_add] at h
  have hsum : ((R \ X).card : ℝ) + X.card = R.card :=
    by exact_mod_cast card_sdiff_add_card_eq_card hxr
  have hupp := contained_proper hu hx (hr.2.trans (card_le_card (compl_subset_compl.mpr hxr)))
  linarith [weigh_contained hu hl,contained_lower hu hr]

omit [Fintype V] in
private theorem two_in_outer {a b c : V}
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j)) (har : A ⊆ R)
    (hn : ∀ i ∈ R \ A, ¬3 ∣ q i)
    (hm : ∀ i ∈ R \ A, ∀ j ∈ R, ∀ l ∉ A, D j l = D i j + D i l)
    (h : hits A a b c ≤ 1) (hr : 2 ≤ hits R a b c) :
    1 ≤ triError 3 q D a b c := by
  have hit (i j l : V) (hi : i ∈ R) (hj : j ∈ R) (ht : hits A i j l ≤ 1) :
      1 ≤ triError 3 q D i j l := by
    have bad (x y z : V) (hx : x ∈ R \ A) (hy : y ∈ R) (hz : z ∉ A) :
        1 ≤ triError 3 q D x y z := by
      by_contra! hh
      exact hn x hx (zero_dist_neutral he hh (hm x hx y hy z hz).symm)
    by_cases hl : l ∈ A
    · have hni : i ∉ A := by intro hi'; simp only [hits,if_pos hi',if_pos hl] at ht; omega
      have hnj : j ∉ A := by intro hj'; simp only [hits,if_pos hj',if_pos hl] at ht; omega
      rw [← triError_right hs q 3]
      exact bad i l j (mem_sdiff.mpr ⟨hi,hni⟩) (har hl) hnj
    by_cases hi' : i ∈ A
    · have hnj : j ∉ A := by intro hj'; simp only [hits,if_pos hi',if_pos hj'] at ht; omega
      rw [← triError_left hs q 3]
      exact bad j i l (mem_sdiff.mpr ⟨hj,hnj⟩) hi hl
    exact bad i j l (mem_sdiff.mpr ⟨hi,hi'⟩) hj hl
  by_cases ha : a ∈ R
  · by_cases hb : b ∈ R
    · exact hit _ _ _ ha hb h
    have hc : c ∈ R := by by_contra hc; simp [hits,ha,hb,hc] at hr
    rw [← triError_right hs q 3]
    exact hit _ _ _ ha hc (by unfold hits at h ⊢; omega)
  have hb : b ∈ R := by
    by_contra hb
    by_cases hc : c ∈ R <;> simp [hits,ha,hb,hc] at hr
  have hc : c ∈ R := by
    by_contra hc
    simp [hits,ha,hb,hc] at hr
  rw [← triError_left hs q 3,← triError_right hs q 3]
  exact hit _ _ _ hb hc (by unfold hits at h ⊢; omega)

private theorem adjacent_count (n m : ℕ) (e : ℝ) (hn : n ≤ m) (hm : m ≤ 3)
    (he : 0 ≤ e) (hp : n ≤ 1 → 2 ≤ m → 1 ≤ e) :
    (m : ℝ) - n + (if n = 1 then (1:ℝ) else 0) ≤
      (if m = 3 then (1:ℝ) else 0) - (if n = 3 then (1:ℝ) else 0) +
        (if m = 1 then (1:ℝ) else 0) + 2 * e := by
  interval_cases m <;> interval_cases n <;> norm_num at * <;> linarith

theorem adjacent_equal (hu : TripleWeights U)
    (he : ∀ i j, Even (D i j + q i + q j))
    (hs : ∀ i j, D i j = D j i) (ha : large A) (hr : large R) (har : A ⊆ R)
    (hn : ∀ i ∈ A, 3 ∣ q i) (hd : ∀ i ∈ R \ A, ∀ j ∈ R, D i j = if j ∈ A then 1 else 0)
    (hm : ∀ i ∈ R \ A, ∀ j ∈ R, ∀ l ∉ A, D j l = D i j + D i l)
    (hb : weigh U (triError 3 q D) + spare U R + spare U A < 1) : R = A := by
  have hx := outside_residue hu he hs ha hr har hn hd (by linarith [spare_nonneg hu ha])
  have hp : weigh U ((fun a b c => (hits R a b c : ℝ)) -
        (fun a b c => (hits A a b c : ℝ)) + sends A) ≤
      weigh U (contained R - contained A + sends R + (2:ℝ) • triError 3 q D) := by
    apply weigh_le hu
    intro a b c
    exact adjacent_count _ _ _ (hits_mono har a b c) (by have := hits_compl R a b c; omega)
      (triError_nonneg _ _ _ a b c) (two_in_outer hs he har hx hm)
  simp only [map_add,map_sub,map_smul,smul_eq_mul,weigh_hits hu] at hp
  by_contra hne
  have hc : (A.card : ℝ) + 1 ≤ R.card := by
    exact_mod_cast card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨har,Ne.symm hne⟩)
  linarith [contained_lower hu ha,weigh_contained hu hr,sends_upper hu hr,sends_lower hu ha]

#print axioms adjacent_equal
end
end HalfCuts
