import LargeGroups
import TreeSeparator
import RerootLevels
import CeilingRadii
import NodeBudget

/-!
# Equality in the radius bound

At equality, every tree level uses all available radius capacity.
Three large groups at one level then contradict the strict cost bound.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A positive radius at depth zero makes the level-band bound strict. -/
theorem total_band_lt_of_zero_depth (h b : V → ℕ) (n : ℕ) (v : V)
    (hv : h v = 0) (hb : 0 < b v) :
    (∑ t ∈ range n, (levelBand h b t).card) < 2 * ∑ i, b i := by
  simp only [levelBand, card_filter]
  rw [sum_comm, mul_sum]
  apply sum_lt_sum
  · intro i _
    rw [← card_filter]
    refine le_trans (card_le_card (t := Ico (h i - b i) (h i + b i)) ?_) ?_
    · intro t ht
      have hit := (mem_filter.mp ht).2
      rw [mem_Ico]
      omega
    rw [Nat.card_Ico]
    omega
  · refine ⟨v, mem_univ _, ?_⟩
    rw [← card_filter]
    have hcard : ((range n).filter fun t ↦ h v ≤ t + b v ∧ t < h v + b v).card ≤
        b v := by
      refine (card_le_card (t := range (b v)) ?_).trans_eq (card_range _)
      intro t ht
      rw [mem_range]
      have hit := (mem_filter.mp ht).2
      simpa only [hv, zero_add] using hit.2
    omega

#print axioms total_band_lt_of_zero_depth

omit [Fintype V] in
/-- Root distance counts the split copies that contain the other endpoint. -/
theorem root_length_eq_filter {r i : V} {L : Multiset (Finset V)}
    (hm : ∀ S ∈ L, S.Nonempty ∧ r ∉ S) :
    lengthSum L r i = (L.filter fun S ↦ i ∈ S).card := by
  induction L using Multiset.induction_on with
  | empty => simp [lengthSum]
  | @cons S L ih =>
      have hr := (hm S (Multiset.mem_cons_self S L)).2
      have hm' : ∀ T ∈ L, T.Nonempty ∧ r ∉ T := by
        intro T hT
        exact hm T (Multiset.mem_cons_of_mem hT)
      rw [lengthSum_cons, ih hm', Multiset.filter_cons]
      by_cases hi : i ∈ S
      · simp [across, hr, hi]
        omega
      · simp [across, hr, hi]

omit [Fintype V] in
/-- The last level of the shorter root path separates its terminal split. -/
theorem last_level_separates {r : V} {L : Multiset (Finset V)}
    (hm : ∀ S ∈ L, S.Nonempty ∧ r ∉ S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    {C : Finset V} (hCL : C ∈ L) {c d : V} (hc : c ∈ C) (hd : d ∉ C)
    (hle : lengthSum L r c ≤ lengthSum L r d) :
    ∃ j k : ↥(levelCuts L (lengthSum L r c - 1)),
      c ∈ j.val ∧ d ∈ k.val ∧ j ≠ k := by
  classical
  let t := lengthSum L r c - 1
  have hcpos : 0 < lengthSum L r c := by
    rw [root_length_eq_filter hm]
    apply Multiset.card_pos.mpr
    intro heq
    have hmem : C ∈ L.filter fun S ↦ c ∈ S :=
      Multiset.mem_filter.mpr ⟨hCL, hc⟩
    rw [heq] at hmem
    simp at hmem
  have hct : t < lengthSum L r c := by omega
  have hdt : t < lengthSum L r d := hct.trans_le hle
  obtain ⟨S, hS, hcS⟩ := (levelCuts_depth (i := c) hm hl t).mp hct
  obtain ⟨T, hT, hdT⟩ := (levelCuts_depth (i := d) hm hl t).mp hdt
  refine ⟨⟨S, hS⟩, ⟨T, hT⟩, hcS, hdT, ?_⟩
  intro heq
  have hST : S = T := Subtype.ext_iff.mp heq
  subst T
  let F := L.filter fun Q ↦ S ⊆ Q
  let G := L.filter fun Q ↦ c ∈ Q
  have hFG : F ≤ G := by
    apply Multiset.le_filter.mpr
    refine ⟨Multiset.filter_le _ _, ?_⟩
    intro Q hQ
    exact (Multiset.mem_filter.mp hQ).2 hcS
  have hCG : C ∈ G := Multiset.mem_filter.mpr ⟨hCL, hc⟩
  have hCF : C ∉ F := by
    intro hCF
    exact hd ((Multiset.mem_filter.mp hCF).2 hdT)
  have hcardlt : F.card < G.card := by
    have hcardle := Multiset.card_le_card hFG
    apply lt_of_le_of_ne hcardle
    intro heqCard
    have hEq : F = G := Multiset.eq_of_le_of_card_le hFG (by omega)
    exact hCF (hEq ▸ hCG)
  have hFt : t < F.card := (mem_filter.mp hS).2.2
  have hGc : G.card = lengthSum L r c := by
    exact (root_length_eq_filter hm).symm
  omega

#print axioms root_length_eq_filter
#print axioms last_level_separates

/-- Equality makes every level tight and excludes three large level groups. -/
theorem sharp_radii_structure {U : V → V → V → ℝ} (hu : TripleWeights U)
    (f : V → V → ℕ)
    (hcost : objective (fun i j ↦ (f i j : ℝ)) (used U) < 2)
    (r : V) (L : Multiset (Finset V)) (b : V → ℕ)
    (hr : b r = 0)
    (hm : ∀ S ∈ L, S.Nonempty ∧ r ∉ S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hz : ∀ S ∈ L, ∃ i ∈ S, b i = 0)
    (hzero : ∀ i j, f i j = 0 → lengthSum L i j ≤ b i + b j)
    (heq : L.card = 2 * ∑ i, b i) :
    (∀ t < L.card, (levelCuts L t).card =
      (levelBand (lengthSum L r) b t).card) ∧
    (∀ v, lengthSum L r v = 0 → b v = 0) ∧
    ∀ t < L.card, ∀ j k : ↥(levelCuts L t), j ≠ k →
      2 ≤ (univ.filter fun a ↦ lengthSum L r a + b a ≤ t).card →
      2 ≤ (j.val.filter fun a ↦ t + b a < lengthSum L r a).card →
      2 ≤ (k.val.filter fun a ↦ t + b a < lengthSum L r a).card → False := by
  classical
  let h := lengthSum L r
  let J (s : ℕ) := Option ↥(levelCuts L s)
  let A (s : ℕ) : J s → Finset V
    | none => univ.filter fun a ↦ h a + b a ≤ s
    | some S => S.val.filter fun a ↦ s + b a < h a
  have hcard (s : ℕ) : Fintype.card (J s) = (levelCuts L s).card + 1 := by
    simp [J]
  have hne (s : ℕ) : ∀ i : J s, (A s i).Nonempty := by
    rintro (_ | S)
    · exact ⟨r, mem_filter.mpr ⟨mem_univ _, by simp [h, hr, lengthSum, across]⟩⟩
    · obtain ⟨a, ha, ha0⟩ := hz S.val (levelCuts_mem S.property)
      have hsa : s < h a :=
        (levelCuts_depth (i := a) hm hl s).mpr ⟨S.val, S.property, ha⟩
      exact ⟨a, mem_filter.mpr ⟨ha, by simpa [ha0] using hsa⟩⟩
  have hdist (s : ℕ) (i j : J s) (hij : i ≠ j) (a : V) (ha : a ∈ A s i)
      (d : V) (hd : d ∈ A s j) : b a + b d < lengthSum L a d := by
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some S =>
        have h₁ := (mem_filter.mp ha).2
        have h₂ := (mem_filter.mp hd).2
        have htri : h d ≤ h a + lengthSum L a d := lengthSum_triangle L r a d
        omega
    | some S =>
      cases j with
      | none =>
        have h₁ := (mem_filter.mp ha).2
        have h₂ := (mem_filter.mp hd).2
        have htri : h a ≤ h d + lengthSum L d a := lengthSum_triangle L r d a
        rw [length_symm L d a] at htri
        omega
      | some T =>
        have hneST : S.val ≠ T.val := fun e ↦ hij (congrArg some (Subtype.ext e))
        have hdisj : Disjoint S.val T.val :=
          levelCuts_pairwise_disjoint hl s S.val S.property T.val T.property hneST
        obtain ⟨haS, h₁⟩ := mem_filter.mp ha
        obtain ⟨hdT, h₂⟩ := mem_filter.mp hd
        have hnot : d ∉ S.val := fun h' ↦ disjoint_left.mp hdisj h' hdT
        have hbound : h a + h d ≤ lengthSum L a d + 2 * s :=
          levelCuts_distance hm hl S.property haS hnot
        omega
  have hdisj (s : ℕ) (i j : J s) (hij : i ≠ j) : Disjoint (A s i) (A s j) := by
    apply disjoint_left.mpr
    intro a hai haj
    have habs := hdist s i j hij a hai a haj
    simp [lengthSum, across] at habs
  have hcross (s : ℕ) (i j : J s) (hij : i ≠ j) (a : V) (ha : a ∈ A s i)
      (d : V) (hd : d ∈ A s j) : 1 ≤ (f a d : ℝ) := by
    have hne0 : f a d ≠ 0 := by
      intro hfd
      exact (Nat.not_lt_of_ge (hzero a d hfd)) (hdist s i j hij a ha d hd)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hne0)
  have hcover (s : ℕ) : ∀ a, a ∈ levelBand h b s ∨ ∃ i, a ∈ A s i := by
    intro a
    by_cases hrange : h a + b a ≤ s
    · exact .inr ⟨none, mem_filter.mpr ⟨mem_univ _, hrange⟩⟩
    by_cases hnear : h a ≤ s + b a
    · exact .inl (mem_filter.mpr ⟨mem_univ _, hnear, by omega⟩)
    have hs : s < h a := by omega
    obtain ⟨S, hS, ha⟩ := (levelCuts_depth (i := a) hm hl s).mp hs
    exact .inr ⟨some ⟨S, hS⟩, mem_filter.mpr ⟨ha, by omega⟩⟩
  have hlevel (s : ℕ) (hs : s < L.card) :
      (levelCuts L s).card ≤ (levelBand h b s).card := by
    by_cases hcutspos : 0 < (levelCuts L s).card
    swap
    · omega
    have hJ : 2 ≤ Fintype.card (J s) := by rw [hcard]; omega
    have hgroup := HalfCuts.subtour_group_cost hu.feasible hJ (A s) (hne s)
      (hdisj s) (fun i j ↦ (f i j : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
      (hcross s)
    have hgroup' : (Fintype.card (J s) : ℝ) +
        ∑ i : J s, ((A s i).card : ℝ) < Fintype.card V + 2 := by
      linarith
    have hcov := cover_count (A s) (levelBand h b s) (hcover s)
    have hnat : Fintype.card (J s) + ∑ i : J s, (A s i).card <
        Fintype.card V + 2 := by
      exact_mod_cast hgroup'
    rw [hcard] at hnat
    omega
  have hsumle := total_band h b L.card
  have hsumcuts := levelCuts_card_sum L
  have hterm : ∀ s ∈ range L.card,
      (levelCuts L s).card ≤ (levelBand h b s).card := by
    intro s hs
    exact hlevel s (mem_range.mp hs)
  have hsumbands : (∑ s ∈ range L.card, (levelBand h b s).card) = L.card := by
    apply Nat.le_antisymm
    · calc
        _ ≤ 2 * ∑ i, b i := hsumle
        _ = L.card := heq.symm
    · calc
        L.card = ∑ s ∈ range L.card, (levelCuts L s).card := hsumcuts.symm
        _ ≤ _ := sum_le_sum hterm
  have hsumeq : (∑ s ∈ range L.card, (levelCuts L s).card) =
      ∑ s ∈ range L.card, (levelBand h b s).card := by
    rw [hsumcuts, hsumbands]
  have hlevels : ∀ s < L.card,
      (levelCuts L s).card = (levelBand h b s).card := by
    intro s hs
    exact (sum_eq_sum_iff_of_le hterm).mp hsumeq s (mem_range.mpr hs)
  have hdepth : ∀ v, h v = 0 → b v = 0 := by
    intro v hv
    by_contra hb
    have hbpos : 0 < b v := Nat.pos_of_ne_zero hb
    have hstrict := total_band_lt_of_zero_depth h b L.card v hv hbpos
    rw [hsumbands] at hstrict
    omega
  refine ⟨?_, hdepth, ?_⟩
  · simpa only [h] using hlevels
  intro t ht j k hjk hroot hj hk
  have hlevelEq : (levelCuts L t).card = (levelBand h b t).card :=
    hlevels t ht
  have hbandEq : (levelBand h b t).card = (levelCuts L t).card := hlevelEq.symm
  have hcutspos : 0 < (levelCuts L t).card := card_pos.mpr ⟨j.val, j.property⟩
  have hJ : 2 ≤ Fintype.card (J t) := by rw [hcard]; omega
  have hrootA : 2 ≤ (A t none).card := by simpa [A, h] using hroot
  have hjA : 2 ≤ (A t (some j)).card := by simpa [A, h] using hj
  have hkA : 2 ≤ (A t (some k)).card := by simpa [A, h] using hk
  have hlarge (i : J t) (hi : i = none ∨ i = some j ∨ i = some k) :
      2 ≤ (A t i).card ∧ 2 ≤ (A t i)ᶜ.card := by
    have hcomp {a d : J t} (had : a ≠ d) (hdcard : 2 ≤ (A t d).card) :
        2 ≤ (A t a)ᶜ.card := by
      apply hdcard.trans
      apply card_le_card
      intro v hv
      exact mem_compl.mpr (fun hva ↦ disjoint_left.mp (hdisj t a d had) hva hv)
    rcases hi with rfl | rfl | rfl
    · exact ⟨hrootA, hcomp (a := none) (d := some j) (by simp) hjA⟩
    · exact ⟨hjA, hcomp (a := some j) (d := none) (by simp) hrootA⟩
    · exact ⟨hkA, hcomp (a := some k) (d := none) (by simp) hrootA⟩
  let G := univ.filter fun i : J t ↦ 2 ≤ (A t i).card ∧ 2 ≤ (A t i)ᶜ.card
  have hsjk : (some j : J t) ≠ some k := by
    intro h
    exact hjk (Option.some.inj h)
  have hthree : ({none, some j, some k} : Finset (J t)).card = 3 := by
    simp [hsjk]
  have hG : 3 ≤ G.card := by
    rw [← hthree]
    apply card_le_card
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    exact mem_filter.mpr ⟨mem_univ _, hlarge i hi⟩
  have hcov := cover_count (A t) (levelBand h b t) (hcover t)
  have hcount : Fintype.card V + 1 ≤
      Fintype.card (J t) + ∑ i : J t, (A t i).card := by
    rw [hbandEq] at hcov
    rw [hcard t]
    omega
  have hbound := hu.large_group_cost hJ (A t) (hne t) (hdisj t)
    (fun i j ↦ (f i j : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) (hcross t)
  change 3 * (Fintype.card (J t) : ℝ) + (G.card : ℝ) +
      3 * ∑ i : J t, ((A t i).card : ℝ) ≤
    3 * Fintype.card V + 3 * objective (fun i j ↦ (f i j : ℝ)) (used U) at hbound
  have hcount' : (Fintype.card V : ℝ) + 1 ≤
      Fintype.card (J t) + ∑ i : J t, ((A t i).card : ℝ) := by
    exact_mod_cast hcount
  have hthree' : (3 : ℝ) ≤ G.card := by exact_mod_cast hG
  linarith

/-- Equality in the radius bound excludes three large level groups. -/
theorem sharp_radii_level {U : V → V → V → ℝ} (hu : TripleWeights U)
    (f : V → V → ℕ)
    (hcost : objective (fun i j ↦ (f i j : ℝ)) (used U) < 2)
    (r : V) (L : Multiset (Finset V)) (b : V → ℕ)
    (hr : b r = 0)
    (hm : ∀ S ∈ L, S.Nonempty ∧ r ∉ S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hz : ∀ S ∈ L, ∃ i ∈ S, b i = 0)
    (hzero : ∀ i j, f i j = 0 → lengthSum L i j ≤ b i + b j)
    (heq : L.card = 2 * ∑ i, b i)
    (t : ℕ) (ht : t < L.card)
    (j k : ↥(levelCuts L t)) (hjk : j ≠ k)
    (hroot : 2 ≤ (univ.filter fun a ↦ lengthSum L r a + b a ≤ t).card)
    (hj : 2 ≤ (j.val.filter fun a ↦ t + b a < lengthSum L r a).card)
    (hk : 2 ≤ (k.val.filter fun a ↦ t + b a < lengthSum L r a).card) : False := by
  exact (sharp_radii_structure hu f hcost r L b hr hm hl hz hzero heq).2.2
    t ht j k hjk hroot hj hk

/-- Equality forces every radius in a terminal shore to vanish. -/
theorem terminal_radii_zero_of_equality {U : V → V → V → ℝ} (hu : TripleWeights U)
    (f : V → V → ℕ)
    (hcost : objective (fun i j ↦ (f i j : ℝ)) (used U) < 2)
    (r : V) (L : Multiset (Finset V)) (b : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hzero : ∀ i j, f i j = 0 → lengthSum L i j ≤ b i + b j)
    (heq : L.card = 2 * ∑ i, b i)
    (hz : ∀ A, terminalSide L A → ∃ i ∈ A, b i = 0) :
    ∀ A, terminalSide L A → ∀ i ∈ A, b i = 0 := by
  intro A hA i hi
  obtain ⟨w, hw, hw0⟩ := hz A hA
  obtain ⟨K, hcard, hlen, hsides, hterminal, hroot, hlam⟩ :=
    reroot_levels hm hl w
  have hproper : ∀ S ∈ K, S.Nonempty ∧ w ∉ S := by
    intro S hS
    exact ⟨(hroot S hS).1.proper.1, (hroot S hS).2⟩
  have hzeroK : ∀ u v, f u v = 0 → lengthSum K u v ≤ b u + b v := by
    intro u v huv
    rw [hlen]
    exact hzero u v huv
  have hzK : ∀ S ∈ K, ∃ u ∈ S, b u = 0 := by
    intro S hS
    have hSS : S ∈ splitSides K := mem_union_left _ (Multiset.mem_toFinset.mpr hS)
    obtain ⟨T, hT, hTS⟩ := exists_terminal_subset hroot hlam hSS
    have hTL : terminalSide L T := by
      apply mem_terminalSides.mp
      rw [← hterminal]
      exact mem_terminalSides.mpr hT
    obtain ⟨u, huT, hu0⟩ := hz T hTL
    exact ⟨u, hTS huT, hu0⟩
  have heqK : K.card = 2 * ∑ u, b u := hcard.trans heq
  have hstructure := sharp_radii_structure hu f hcost w K b hw0 hproper hlam hzK
    hzeroK heqK
  apply hstructure.2.1 i
  rw [hlen]
  exact hA.2.2 w hw i hi

/-- Three terminal shores make the radius bound strict. -/
theorem strict_radius_sum {U : V → V → V → ℝ} (hu : TripleWeights U)
    (f : V → V → ℕ)
    (hcost : objective (fun i j ↦ (f i j : ℝ)) (used U) < 2)
    (r : V) (L : Multiset (Finset V)) (b : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hzero : ∀ i j, f i j = 0 → lengthSum L i j ≤ b i + b j)
    (hz : ∀ A, terminalSide L A → ∃ i ∈ A, b i = 0)
    (ht : 3 ≤ (terminalSides L).card) :
    L.card < 2 * ∑ i, b i := by
  classical
  have hproper : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ := by
    intro S hS
    exact ⟨(hm S hS).1.proper.1, (hm S hS).1.proper.2⟩
  have hle := radius_sum_bound hu.feasible f hcost L hproper b hzero
  by_contra hnlt
  have heq : L.card = 2 * ∑ i, b i := Nat.le_antisymm hle (not_lt.mp hnlt)
  have hallzero := terminal_radii_zero_of_equality hu f hcost r L b hm hl hzero heq hz
  let T := terminalSides L
  obtain ⟨A, hAT⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) ht)
  have hcardA : (T.erase A).card = T.card - 1 := card_erase_of_mem hAT
  have htwo : 2 ≤ (T.erase A).card := by
    rw [hcardA]
    exact Nat.le_sub_of_add_le ht
  obtain ⟨B, hBT, C, hCT, hBC⟩ := one_lt_card.mp (by omega : 1 < (T.erase A).card)
  have hAB : A ≠ B := fun h ↦ not_mem_erase A T (h ▸ hBT)
  have hAC : A ≠ C := fun h ↦ not_mem_erase A T (h ▸ hCT)
  have hBT' : B ∈ T := mem_of_mem_erase hBT
  have hCT' : C ∈ T := mem_of_mem_erase hCT
  have hA := mem_terminalSides.mp hAT
  have hB := mem_terminalSides.mp hBT'
  have hC := mem_terminalSides.mp hCT'
  have hdAB := splitCells_disjoint (terminalSide_mem_splitCells hA)
    (terminalSide_mem_splitCells hB) hAB
  have hdAC := splitCells_disjoint (terminalSide_mem_splitCells hA)
    (terminalSide_mem_splitCells hC) hAC
  have hdBC := splitCells_disjoint (terminalSide_mem_splitCells hB)
    (terminalSide_mem_splitCells hC) hBC
  obtain ⟨w, hw⟩ := hA.2.1
  have hw0 : b w = 0 := hallzero A hA w hw
  obtain ⟨K, hcard, hlen, hsides, hterminal, hroot, hlam⟩ :=
    reroot_levels hm hl w
  have hproperK : ∀ S ∈ K, S.Nonempty ∧ w ∉ S := by
    intro S hS
    exact ⟨(hroot S hS).1.proper.1, (hroot S hS).2⟩
  have hzeroK : ∀ u v, f u v = 0 → lengthSum K u v ≤ b u + b v := by
    intro u v huv
    rw [hlen]
    exact hzero u v huv
  have hAK : terminalSide K A := by
    apply mem_terminalSides.mp
    rw [hterminal]
    exact hAT
  have hBK : terminalSide K B := by
    apply mem_terminalSides.mp
    rw [hterminal]
    exact hBT'
  have hCK : terminalSide K C := by
    apply mem_terminalSides.mp
    rw [hterminal]
    exact hCT'
  have hzK : ∀ S ∈ K, ∃ u ∈ S, b u = 0 := by
    intro S hS
    have hSS : S ∈ splitSides K := mem_union_left _ (Multiset.mem_toFinset.mpr hS)
    obtain ⟨Q, hQ, hQS⟩ := exists_terminal_subset hroot hlam hSS
    have hQL : terminalSide L Q := by
      apply mem_terminalSides.mp
      rw [← hterminal]
      exact mem_terminalSides.mpr hQ
    obtain ⟨u, huQ, hu0⟩ := hz Q hQL
    exact ⟨u, hQS huQ, hu0⟩
  have heqK : K.card = 2 * ∑ u, b u := hcard.trans heq
  have hstructure := sharp_radii_structure hu f hcost w K b hw0 hproperK hlam hzK
    hzeroK heqK
  have hzeroT (X : Finset V) (hX : terminalSide K X) : ∀ u ∈ X, b u = 0 := by
    intro u hu
    have hXL : terminalSide L X := by
      apply mem_terminalSides.mp
      rw [← hterminal]
      exact mem_terminalSides.mpr hX
    exact hallzero X hXL u hu
  have hrootLarge (t : ℕ) :
      2 ≤ (univ.filter fun a ↦ lengthSum K w a + b a ≤ t).card := by
    have hAlarge : 2 ≤ A.card := (splitSide_large (fun S hS ↦ (hroot S hS).1) hAK.1).1
    apply hAlarge.trans
    apply card_le_card
    intro a ha
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [hzeroT A hAK a ha, hAK.2.2 w hw a ha]
    omega
  have hgroupLarge (X : Finset V) (hX : terminalSide K X) (x : V) (hx : x ∈ X)
      (t : ℕ) (htx : t < lengthSum K w x) (S : Finset V)
      (hS : S ∈ levelCuts K t) (hxS : x ∈ S) :
      2 ≤ (S.filter fun a ↦ t + b a < lengthSum K w a).card := by
    have hXlarge : 2 ≤ X.card := (splitSide_large (fun Q hQ ↦ (hroot Q hQ).1) hX.1).1
    have hXcell := terminalSide_mem_splitCells hX
    have hSS : S ∈ splitSides K :=
      mem_union_left _ (Multiset.mem_toFinset.mpr (levelCuts_mem hS))
    have hsub : X ⊆ S := by
      rcases splitSide_cell_uniform hXcell hSS with hXS | hdisj
      · exact hXS
      · exact (disjoint_left.mp hdisj hx hxS).elim
    apply hXlarge.trans
    apply card_le_card
    intro a ha
    apply mem_filter.mpr
    refine ⟨hsub ha, ?_⟩
    rw [hzeroT X hX a ha]
    have hxa : lengthSum K x a = 0 := hX.2.2 x hx a ha
    have h₁ := lengthSum_triangle K w x a
    have h₂ := lengthSum_triangle K w a x
    rw [length_symm K a x, hxa, add_zero] at h₂
    rw [hxa, add_zero] at h₁
    omega
  obtain ⟨u, hu⟩ := hB.2.1
  obtain ⟨v, hv⟩ := hC.2.1
  have hBmem : B ∈ K :=
    splitSide_mem_of_away_root hroot hw hBK.1 hdAB.symm
  have hCmem : C ∈ K :=
    splitSide_mem_of_away_root hroot hw hCK.1 hdAC.symm
  by_cases huv : lengthSum K w u ≤ lengthSum K w v
  · obtain ⟨j, k, huj, hvk, hjk⟩ :=
      last_level_separates hproperK hlam hBmem hu
        (fun hvB ↦ disjoint_left.mp hdBC hvB hv) huv
    let t := lengthSum K w u - 1
    have hut : t < lengthSum K w u := by
      have hpos := (levelCuts_depth (i := u) hproperK hlam t).mpr ⟨j.val, j.property, huj⟩
      exact hpos
    have hvt : t < lengthSum K w v := hut.trans_le huv
    have htK : t < K.card := by
      have hfilter := (mem_filter.mp j.property).2.2
      have hlecard := Multiset.card_le_card (Multiset.filter_le (fun Q ↦ j.val ⊆ Q) K)
      omega
    exact hstructure.2.2 t htK j k hjk (hrootLarge t)
      (hgroupLarge B hBK u hu t hut j.val j.property huj)
      (hgroupLarge C hCK v hv t hvt k.val k.property hvk)
  · have hvu : lengthSum K w v ≤ lengthSum K w u := by omega
    obtain ⟨j, k, hvj, huk, hjk⟩ :=
      last_level_separates hproperK hlam hCmem hv
        (fun huC ↦ disjoint_left.mp hdBC hu huC) hvu
    let t := lengthSum K w v - 1
    have hvt : t < lengthSum K w v := by
      exact (levelCuts_depth (i := v) hproperK hlam t).mpr ⟨j.val, j.property, hvj⟩
    have hut : t < lengthSum K w u := hvt.trans_le hvu
    have htK : t < K.card := by
      have hfilter := (mem_filter.mp j.property).2.2
      have hlecard := Multiset.card_le_card (Multiset.filter_le (fun Q ↦ j.val ⊆ Q) K)
      omega
    exact hstructure.2.2 t htK j k hjk (hrootLarge t)
      (hgroupLarge C hCK v hv t hvt j.val j.property hvj)
      (hgroupLarge B hBK u hu t hut k.val k.property huk)

#print axioms sharp_radii_structure
#print axioms sharp_radii_level
#print axioms terminal_radii_zero_of_equality
#print axioms strict_radius_sum

end
end HalfCuts
