import MatchingDecomposition

/-!
# Matching on the ends of a graph of degree two or three

A dart is one end of an edge. The involution `rev` exchanges the two ends.
The map `site` gives the vertex at a dart. Each edge must connect distinct vertices.
On a graph without bridges, an even subgraph can include each edge with probability two thirds.

The matching table has one external edge for each pair of opposite darts.
Each local block has two or three darts and gives each dart a row sum of `4 / 3`.
An odd set of darts cuts an odd number of external edges.
If the set splits a vertex, the local block adds `4 / 3` or more.
If no vertex splits, the bridge condition gives three or more external edges.

In a matching, select each dart with a mate at the same vertex.
The selected darts occur in pairs at each vertex.
-/

namespace CutParityLaw

open Finset FractionalCuts
noncomputable section

variable {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V]

/-- Each dart has one third of its matching weight on the opposite dart.
The other darts at its vertex share the rest. The degree convention is two. -/
def dartTable (site : D → V) (rev : D → D) (a b : D) : ℝ :=
  (if rev a = b then 2/3 else 0) +
  (if site a = site b ∧ a ≠ b then
    (if (univ.filter (fun z => site z = site a)).card = 2 then 4/3 else 2/3)
   else 0)

end

noncomputable section

private def extAtom {D : Type} [DecidableEq D] (rev : D → D) (a b : D) : ℝ :=
  if rev a = b then 2 else 0

private def extPart {D : Type} [DecidableEq D] (rev : D → D) (a b : D) : ℝ :=
  if rev a = b then 2 / 3 else 0

private def localPart {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
    (site : D → V) (a b : D) : ℝ :=
  if site a = site b ∧ a ≠ b then
    (if (univ.filter (fun z => site z = site a)).card = 2 then 4 / 3 else 2 / 3)
  else 0

private lemma extAtom_atom {D V : Type} [Fintype D] [DecidableEq D]
    (site : D → V) (rev : D → D)
    (hrev : Function.Involutive rev)
    (hother : ∀ a, site a ≠ site (rev a)) :
    OddMatching.Atom (extAtom rev) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    unfold extAtom
    have hiff : rev a = b ↔ rev b = a :=
      ⟨fun h => by rw [← h, hrev a], fun h => by rw [← h, hrev b]⟩
    rw [if_congr hiff rfl rfl]
  · intro a
    have hne : rev a ≠ a := fun h => hother a (congrArg site h.symm)
    simp [extAtom, hne]
  · intro a
    simp [extAtom]
  · intro a b
    unfold extAtom
    split_ifs <;> simp

private lemma dartTable_symm {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
    (site : D → V) (rev : D → D) (hrev : Function.Involutive rev) (a b : D) :
    dartTable site rev a b = dartTable site rev b a := by
  unfold dartTable
  have hiff : rev a = b ↔ rev b = a :=
    ⟨fun h => by rw [← h, hrev a], fun h => by rw [← h, hrev b]⟩
  congr 1
  · rw [if_congr hiff rfl rfl]
  · by_cases h : site a = site b ∧ a ≠ b
    · have h' : site b = site a ∧ b ≠ a := ⟨h.1.symm, h.2.symm⟩
      rw [if_pos h, if_pos h', h.1]
    · have h' : ¬ (site b = site a ∧ b ≠ a) := fun hb => h ⟨hb.1.symm, hb.2.symm⟩
      rw [if_neg h, if_neg h']

private lemma dartTable_diag {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
    (site : D → V) (rev : D → D) (hother : ∀ a, site a ≠ site (rev a)) (a : D) :
    dartTable site rev a a = 0 := by
  have hne : rev a ≠ a := fun h => hother a (congrArg site h.symm)
  simp [dartTable, hne]

private lemma localPart_nonneg {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
    (site : D → V) (a b : D) : 0 ≤ localPart site a b := by
  unfold localPart
  split_ifs <;> norm_num

private lemma dartTable_nonneg {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
    (site : D → V) (rev : D → D) (a b : D) : 0 ≤ dartTable site rev a b := by
  unfold dartTable
  split_ifs <;> norm_num

private lemma dartTable_row {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
    (site : D → V) (rev : D → D)
    (hdeg : ∀ v, (univ.filter (fun z => site z = v)).card = 2 ∨
      (univ.filter (fun z => site z = v)).card = 3)
    (a : D) : ∑ b, dartTable site rev a b = 2 := by
  unfold dartTable
  rw [Finset.sum_add_distrib]
  have hext : (∑ b : D, if rev a = b then (2 / 3 : ℝ) else 0) = 2 / 3 := by simp
  let C : Finset D := univ.filter (fun z => site z = site a)
  have hfilter : univ.filter (fun b => site a = site b ∧ a ≠ b) = C.erase a := by
    ext b
    simp [C, eq_comm, ne_comm, and_comm]
  have haC : a ∈ C := by simp [C]
  have hloc :
      (∑ b : D, if site a = site b ∧ a ≠ b then
          (if C.card = 2 then (4 / 3 : ℝ) else 2 / 3) else 0) =
        ((C.erase a).card : ℝ) * (if C.card = 2 then (4 / 3 : ℝ) else 2 / 3) := by
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul]
  rw [hext]
  change 2 / 3 + (∑ b : D, if site a = site b ∧ a ≠ b then
      (if C.card = 2 then (4 / 3 : ℝ) else 2 / 3) else 0) = 2
  rw [hloc, Finset.card_erase_of_mem haC]
  rcases hdeg (site a) with h2 | h3
  · rw [h2]
    norm_num
  · rw [h3]
    norm_num

private lemma cutWeight_extAtom {D : Type} [Fintype D] [DecidableEq D]
    (rev : D → D) (S : Finset D) :
    cutWeight (extAtom rev) S = 2 * ((S.filter (fun a => rev a ∉ S)).card : ℝ) := by
  unfold cutWeight crossWeight extAtom
  have hinner : ∀ a ∈ S,
      (∑ b ∈ Sᶜ, if rev a = b then (2 : ℝ) else 0) = if rev a ∉ S then 2 else 0 := by
    intro a _
    simp
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma cutWeight_extPart {D : Type} [Fintype D] [DecidableEq D]
    (rev : D → D) (S : Finset D) :
    cutWeight (extPart rev) S = (2 / 3 : ℝ) * ((S.filter (fun a => rev a ∉ S)).card : ℝ) := by
  unfold cutWeight crossWeight extPart
  have hinner : ∀ a ∈ S,
      (∑ b ∈ Sᶜ, if rev a = b then (2 / 3 : ℝ) else 0) = if rev a ∉ S then 2 / 3 else 0 := by
    intro a _
    simp
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma odd_ext_crossings {D V : Type} [Fintype D] [DecidableEq D]
    (site : D → V) (rev : D → D)
    (hrev : Function.Involutive rev)
    (hother : ∀ a, site a ≠ site (rev a))
    (S : Finset D) (hS : Odd S.card) :
    (S.filter (fun a => rev a ∉ S)).card = 1 ∨ 3 ≤ (S.filter (fun a => rev a ∉ S)).card := by
  have hAtom := extAtom_atom site rev hrev hother
  obtain ⟨n, hn⟩ := hAtom.region_sum_four S (fun _ _ => 1) (fun _ _ => rfl)
  simp only [Nat.cast_one, one_mul] at hn
  have hcut := cutWeight_eq_two_mul_card_sub hAtom.row S
  rw [cutWeight_extAtom] at hcut
  unfold crossWeight at hcut
  rw [hn] at hcut
  have heqR : (((S.filter (fun a => rev a ∉ S)).card + 2 * n : ℕ) : ℝ) = (S.card : ℝ) := by
    push_cast
    linarith
  have heq : (S.filter (fun a => rev a ∉ S)).card + 2 * n = S.card := by
    exact_mod_cast heqR
  obtain ⟨k, hk⟩ := hS
  omega

private lemma local_cut_of_split {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
    (site : D → V)
    (hdeg : ∀ v, (univ.filter (fun z => site z = v)).card = 2 ∨
      (univ.filter (fun z => site z = v)).card = 3)
    (S : Finset D) {a b : D} (ha : a ∈ S) (hb : b ∈ Sᶜ) (hsite : site a = site b) :
    (4 / 3 : ℝ) ≤ cutWeight (localPart site) S := by
  let v : V := site a
  let C : Finset D := univ.filter (fun z => site z = v)
  let A : Finset D := C ∩ S
  let B : Finset D := C ∩ Sᶜ
  have hsub : crossWeight (localPart site) A B ≤ cutWeight (localPart site) S := by
    unfold cutWeight crossWeight
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (inter_subset_right : A ⊆ S)
      fun x _ _ => Finset.sum_nonneg fun y _ => localPart_nonneg site x y)
    refine Finset.sum_le_sum fun x _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (inter_subset_right : B ⊆ Sᶜ)
        fun y _ _ => localPart_nonneg site x y
  have hval : crossWeight (localPart site) A B =
      (A.card : ℝ) * (B.card : ℝ) * (if C.card = 2 then (4 / 3 : ℝ) else 2 / 3) := by
    unfold crossWeight
    have hterm : ∀ x ∈ A, ∀ y ∈ B,
        localPart site x y = if C.card = 2 then (4 / 3 : ℝ) else 2 / 3 := by
      intro x hx y hy
      have hxC : site x = v := (mem_filter.mp (mem_inter.mp hx).1).2
      have hyC : site y = v := (mem_filter.mp (mem_inter.mp hy).1).2
      have hxy : x ≠ y := fun h =>
        (mem_compl.mp (mem_inter.mp hy).2) (h ▸ (mem_inter.mp hx).2)
      have hsite_xy : site x = site y := hxC.trans hyC.symm
      unfold localPart
      rw [if_pos ⟨hsite_xy, hxy⟩, hxC]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy]
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨a, mem_inter.mpr ⟨by simp [C, v], ha⟩⟩
  have hBpos : 1 ≤ B.card :=
    Finset.card_pos.mpr ⟨b, mem_inter.mpr ⟨by simp [C, v, hsite], hb⟩⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    exact (mem_compl.mp (mem_inter.mp hzB).2) (mem_inter.mp hzA).2
  have hunion : A ∪ B = C := by
    ext z
    by_cases hz : z ∈ S <;> simp [A, B, hz]
  have hcard : A.card + B.card = C.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hge : (4 / 3 : ℝ) ≤ crossWeight (localPart site) A B := by
    rw [hval]
    rcases hdeg v with h2 | h3
    · change C.card = 2 at h2
      have hA1 : A.card = 1 := by omega
      have hB1 : B.card = 1 := by omega
      rw [h2, hA1, hB1]
      norm_num
    · change C.card = 3 at h3
      have hcases : (A.card = 1 ∧ B.card = 2) ∨ (A.card = 2 ∧ B.card = 1) := by omega
      rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · rw [h3, hA, hB]
        norm_num
      · rw [h3, hA, hB]
        norm_num
  linarith

/-- The dart table of a bridgeless graph of degree two or three is an odd-matching point. -/
theorem dart_point {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
    (site : D → V) (rev : D → D)
    (hrev : Function.Involutive rev)
    (hother : ∀ a, site a ≠ site (rev a))
    (hdeg : ∀ v, (univ.filter (fun z => site z = v)).card = 2 ∨
      (univ.filter (fun z => site z = v)).card = 3)
    (hbridge : ∀ f : V → Bool,
      (univ.filter (fun a => f (site a) = true ∧ f (site (rev a)) = false)).card ≠ 1) :
    OddMatching.Point (dartTable site rev) := by
  refine ⟨dartTable_symm site rev hrev, dartTable_diag site rev hother,
    dartTable_nonneg site rev, dartTable_row site rev hdeg, ?_⟩
  intro S hS
  have hsplit :
      cutWeight (dartTable site rev) S =
        cutWeight (extPart rev) S + cutWeight (localPart site) S := by
    unfold cutWeight crossWeight dartTable extPart localPart
    simp_rw [Finset.sum_add_distrib]
  rw [hsplit, cutWeight_extPart]
  have hloc_nn : 0 ≤ cutWeight (localPart site) S := by
    unfold cutWeight crossWeight
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => localPart_nonneg site a b
  have hodd := odd_ext_crossings site rev hrev hother S hS
  by_cases hdiv : ∃ a ∈ S, ∃ b ∈ Sᶜ, site a = site b
  · obtain ⟨a, ha, b, hb, hsite⟩ := hdiv
    have hloc := local_cut_of_split site hdeg S ha hb hsite
    have hext1 : 1 ≤ (S.filter (fun a => rev a ∉ S)).card := by omega
    have hext1R : (1 : ℝ) ≤ ((S.filter (fun a => rev a ∉ S)).card : ℝ) := by
      exact_mod_cast hext1
    linarith
  · push_neg at hdiv
    let f : V → Bool := fun v => decide (∃ z : D, site z = v ∧ z ∈ S)
    have hf : ∀ a : D, f (site a) = true ↔ a ∈ S := by
      intro a
      simp only [f, decide_eq_true_eq]
      constructor
      · rintro ⟨z, hzsite, hzS⟩
        by_contra haS
        exact hdiv z hzS a (mem_compl.mpr haS) hzsite
      · intro haS
        exact ⟨a, rfl, haS⟩
    have hfilt :
        univ.filter (fun a => f (site a) = true ∧ f (site (rev a)) = false) =
          S.filter (fun a => rev a ∉ S) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, Bool.eq_false_iff, ne_eq, hf]
    have hne1 : (S.filter (fun a => rev a ∉ S)).card ≠ 1 := by
      rw [← hfilt]
      exact hbridge f
    have hext3 : 3 ≤ (S.filter (fun a => rev a ∉ S)).card := by omega
    have hext3R : (3 : ℝ) ≤ ((S.filter (fun a => rev a ∉ S)).card : ℝ) := by
      exact_mod_cast hext3
    linarith

#print axioms dart_point

/-- Each matching point on `dartTable` gives a dart mixture with symmetric indicators,
even vertex counts, and marginal weight two thirds. -/
theorem dart_mixture {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
    (site : D → V) (rev : D → D)
    (hrev : Function.Involutive rev)
    (hother : ∀ a, site a ≠ site (rev a))
    (hpoint : OddMatching.Point (dartTable site rev)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (X : Ω → D → Bool),
      (∀ w, 0 ≤ μ w) ∧ (∑ w, μ w = 1) ∧
      (∀ w a, X w (rev a) = X w a) ∧
      (∀ w v, Even ((univ.filter fun a => site a = v ∧ X w a = true).card)) ∧
      (∀ a, (∑ w, if X w a then μ w else 0) = 2/3) := by
  classical
  rcases hpoint.mixture with ⟨Ω, hΩ, μ, M, hμ, hμsum, hM, hval⟩
  let X : Ω → D → Bool := fun w a => decide (0 < μ w ∧ M w a (rev a) = 0)
  have hX_iff (w : Ω) (a : D) : X w a = true ↔ 0 < μ w ∧ M w a (rev a) = 0 := by
    simp [X]
  have hsupp (w : Ω) (a b : D) (hpos : 0 < μ w) (h2 : M w a b = 2) :
      rev a = b ∨ (site a = site b ∧ a ≠ b) := by
    have htable_pos : 0 < dartTable site rev a b := by
      rw [← hval a b]
      have hterm : 0 < μ w * M w a b := by
        rw [h2]
        linarith
      refine lt_of_lt_of_le hterm ?_
      exact single_le_sum (f := fun i => μ i * M i a b)
        (fun i _ => mul_nonneg (hμ i) ((hM i).nonneg a b)) (mem_univ w)
    by_contra h
    have h1 : rev a ≠ b := fun heq => h (Or.inl heq)
    have h2' : ¬ (site a = site b ∧ a ≠ b) := fun hs => h (Or.inr hs)
    have hzero : dartTable site rev a b = 0 := by
      simp [dartTable, h1, h2']
    linarith
  have hrev_X (w : Ω) (a : D) : X w (rev a) = X w a := by
    apply Bool.eq_iff_iff.mpr
    rw [hX_iff, hX_iff, hrev a, (hM w).symm (rev a) a]
  have heven (w : Ω) (v : V) :
      Even ((univ.filter fun a => site a = v ∧ X w a = true).card) := by
    let S : Finset D := univ.filter fun a => site a = v ∧ X w a = true
    by_contra hodd
    have hcut : cutWeight (M w) S = 0 := by
      unfold cutWeight crossWeight
      refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
      by_contra hne
      have h2 : M w a b = 2 := ((hM w).entries a b).resolve_left hne
      have hsa : site a = v := (mem_filter.mp ha).2.1
      have hXa : 0 < μ w ∧ M w a (rev a) = 0 := (hX_iff w a).mp (mem_filter.mp ha).2.2
      have hne_rev : rev a ≠ b := by
        rintro rfl
        linarith [hXa.2, h2]
      have hsite : site a = site b := ((hsupp w a b hXa.1 h2).resolve_left hne_rev).1
      have hsb : site b = v := hsite.symm.trans hsa
      have hba : M w b a = 2 := by
        rw [(hM w).symm b a]
        exact h2
      have hbrevs : M w b (rev b) = 0 := by
        rcases (hM w).entries b (rev b) with h0 | h2'
        · exact h0
        · obtain ⟨m, _, huniq⟩ := (hM w).exists_mate b
          have har : a = rev b := (huniq a hba).trans (huniq (rev b) h2').symm
          have hsame : site b = site (rev b) := by
            rw [← har, hsite]
          exact (hother b hsame).elim
      have hbS : b ∈ S :=
        mem_filter.mpr ⟨mem_univ b, hsb, (hX_iff w b).mpr ⟨hXa.1, hbrevs⟩⟩
      exact (mem_compl.mp hb) hbS
    have hge := (hM w).point.odd S (Nat.not_even_iff_odd.mp hodd)
    linarith
  have hmarginal (a : D) : (∑ w, if X w a then μ w else 0) = 2 / 3 := by
    have hdiag_rev : dartTable site rev a (rev a) = 2 / 3 := by
      unfold dartTable
      have hns : ¬ (site a = site (rev a) ∧ a ≠ rev a) := fun h => hother a h.1
      simp [hns]
    have hterm (w : Ω) :
        (if X w a then μ w else 0) = μ w - μ w * M w a (rev a) / 2 := by
      rcases (hμ w).eq_or_lt with h0 | hpos
      · rw [← h0]
        simp
      · rcases (hM w).entries a (rev a) with hm0 | hm2
        · have hXt : X w a = true := (hX_iff w a).mpr ⟨hpos, hm0⟩
          simp [hXt, hm0]
        · have hXf : X w a = false := by
            by_contra ht
            have hXt : X w a = true := Bool.eq_true_of_not_eq_false ht
            have := ((hX_iff w a).mp hXt).2
            linarith
          simp [hXf, hm2]
    simp_rw [hterm]
    rw [sum_sub_distrib, hμsum, ← sum_div, hval a (rev a), hdiag_rev]
    norm_num
  exact ⟨Ω, hΩ, μ, X, hμ, hμsum, hrev_X, heven, hmarginal⟩

#print axioms dart_mixture

/-- A finite distribution on even subgraphs uses each edge with probability two thirds. -/
theorem two_thirds_darts {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
    (site : D → V) (rev : D → D)
    (hrev : Function.Involutive rev)
    (hother : ∀ a, site a ≠ site (rev a))
    (hdeg : ∀ v, (univ.filter (fun z => site z = v)).card = 2 ∨
      (univ.filter (fun z => site z = v)).card = 3)
    (hbridge : ∀ f : V → Bool,
      (univ.filter (fun a => f (site a) = true ∧ f (site (rev a)) = false)).card ≠ 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (X : Ω → D → Bool),
      (∀ w, 0 ≤ μ w) ∧ (∑ w, μ w = 1) ∧
      (∀ w a, X w (rev a) = X w a) ∧
      (∀ w v, Even ((univ.filter fun a => site a = v ∧ X w a = true).card)) ∧
      (∀ a, (∑ w, if X w a then μ w else 0) = 2/3) :=
  dart_mixture site rev hrev hother (dart_point site rev hrev hother hdeg hbridge)

#print axioms two_thirds_darts

end
end CutParityLaw
