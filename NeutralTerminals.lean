import FourTerminals

/-!
# Neutral terminal shores

A small triangle-error and split-slack budget makes every terminal shore neutral.
All neutral terminal shores then contribute to one residue bound.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

private def awaySide (r : V) (A : Finset V) : Finset V :=
  if r ∈ A then Aᶜ else A

private theorem awaySide_mem {r : V} {L : Multiset (Finset V)}
    (hm : ∀ S ∈ L, r ∉ S) {A : Finset V} (hA : A ∈ splitSides L) :
    awaySide r A ∈ L := by
  rcases splitSide_mem_or_compl_mem hA with h | h
  · by_cases hr : r ∈ A
    · exact (hm A h hr).elim
    · simpa [awaySide, hr] using h
  · by_cases hr : r ∈ A
    · simpa [awaySide, hr] using h
    · exact (hm Aᶜ h (mem_compl.mpr hr)).elim

private theorem awaySide_across (r : V) (A : Finset V) (i j : V) :
    across (awaySide r A) i j = across A i j := by
  by_cases hr : r ∈ A
  · simp [awaySide, hr, across_compl]
  · simp [awaySide, hr]

private theorem awaySide_spare (U : V → V → V → ℝ) (r : V) (A : Finset V) :
    spare U (awaySide r A) = spare U A := by
  by_cases hr : r ∈ A
  · simp [awaySide, hr, spare_compl]
  · simp [awaySide, hr]

private theorem awaySide_injective {r : V} {L : Multiset (Finset V)}
    (ht : 3 ≤ (terminalSides L).card) :
    Set.InjOn (awaySide r) (terminalSides L) := by
  intro A hAT B hBT heq
  by_contra hne
  have hcardA : ((terminalSides L).erase A).card = (terminalSides L).card - 1 :=
    card_erase_of_mem hAT
  have hBe : B ∈ (terminalSides L).erase A := mem_erase.mpr ⟨Ne.symm hne, hBT⟩
  have hcardB : (((terminalSides L).erase A).erase B).card =
      ((terminalSides L).erase A).card - 1 := card_erase_of_mem hBe
  have hrest : 0 < (((terminalSides L).erase A).erase B).card := by
    rw [hcardB, hcardA]
    omega
  obtain ⟨C, hC⟩ := card_pos.mp hrest
  have hCe := mem_erase.mp hC
  have hCA := (mem_erase.mp hCe.2).1
  have hCT := (mem_erase.mp hCe.2).2
  have ha := mem_terminalSides.mp hAT
  have hb := mem_terminalSides.mp hBT
  have hc := mem_terminalSides.mp hCT
  have hab := splitCells_disjoint (terminalSide_mem_splitCells ha)
    (terminalSide_mem_splitCells hb) hne
  have hac := splitCells_disjoint (terminalSide_mem_splitCells ha)
    (terminalSide_mem_splitCells hc) hCA.symm
  have hbc := splitCells_disjoint (terminalSide_mem_splitCells hb)
    (terminalSide_mem_splitCells hc) hCe.1.symm
  obtain ⟨a, haA⟩ := ha.2.1
  obtain ⟨c, hcC⟩ := hc.2.1
  by_cases hra : r ∈ A <;> by_cases hrb : r ∈ B
  · exact disjoint_left.mp hab hra hrb
  · have hAB : Aᶜ = B := by simpa [awaySide, hra, hrb] using heq
    have hca := disjoint_left.mp hac.symm hcC
    have hcb := disjoint_left.mp hbc.symm hcC
    exact hcb (hAB ▸ mem_compl.mpr hca)
  · have hAB : A = Bᶜ := by simpa [awaySide, hra, hrb] using heq
    have hca := disjoint_left.mp hac.symm hcC
    have hcb := disjoint_left.mp hbc.symm hcC
    exact hca (hAB ▸ mem_compl.mpr hcb)
  · have hAB : A = B := by simpa [awaySide, hra, hrb] using heq
    exact hne hAB

private theorem terminal_leg_pos {r : V} {L : Multiset (Finset V)}
    (hm : ∀ S ∈ L, r ∉ S) {A : Finset V} (hA : terminalSide L A)
    {i j l : V} (hi : i ∈ A) (hj : j ∉ A) (hl : l ∉ A) :
    0 < legLen L i j l := by
  let S := awaySide r A
  have hS : S ∈ L := awaySide_mem hm hA.1
  let R := L.erase S
  have hLR : S ::ₘ R = L := Multiset.cons_erase hS
  have htri := lengthSum_triangle R j i l
  rw [length_symm R j i] at htri
  rw [← hLR]
  unfold legLen
  rw [lengthSum_cons, lengthSum_cons, lengthSum_cons]
  have hij : across S i j = 1 := by
    rw [show S = awaySide r A from rfl, awaySide_across]
    simp [across, hi, hj]
  have hil : across S i l = 1 := by
    rw [show S = awaySide r A from rfl, awaySide_across]
    simp [across, hi, hl]
  have hjl : across S j l = 0 := by
    rw [show S = awaySide r A from rfl, awaySide_across]
    simp [across, hj, hl]
  rw [hij, hil, hjl]
  omega

private theorem terminal_row {L : Multiset (Finset V)} {A : Finset V}
    (hA : terminalSide L A) {i j : V} (hi : i ∈ A) (hj : j ∈ A) :
    lengthSum L i j = 0 ∧ ∀ v, lengthSum L i v = lengthSum L j v := by
  refine ⟨hA.2.2 i hi j hj, fun v => ?_⟩
  have h1 := lengthSum_triangle L i j v
  have h2 := lengthSum_triangle L j i v
  have h3 := hA.2.2 i hi j hj
  have h4 := hA.2.2 j hj i hi
  omega

private theorem toFinset_spare_le (hu : TripleWeights U) (L : Multiset (Finset V))
    (hm : ∀ S ∈ L, large S) :
    ∑ S ∈ L.toFinset, spare U S ≤ (L.map (spare U)).sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons S M ih =>
      have hSlarge : large S := hm S (Multiset.mem_cons_self S M)
      have hM : ∀ A ∈ M, large A := by
        intro A hA
        exact hm A (Multiset.mem_cons_of_mem hA)
      specialize ih hM
      simp only [Multiset.toFinset_cons, Multiset.map_cons, Multiset.sum_cons]
      by_cases hSM : S ∈ M.toFinset
      · rw [insert_eq_of_mem hSM]
        exact ih.trans (le_add_of_nonneg_left (spare_nonneg hu hSlarge))
      · rw [sum_insert hSM]
        exact add_le_add le_rfl ih

private theorem terminal_spare_le (hu : TripleWeights U) {r : V}
    {L : Multiset (Finset V)} (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (ht : 3 ≤ (terminalSides L).card) :
    ∑ A ∈ terminalSides L, spare U A ≤ totalSpare U L := by
  let T := terminalSides L
  let F := T.image (awaySide r)
  have hinj : Set.InjOn (awaySide r) T := awaySide_injective ht
  have hmem : F ⊆ L.toFinset := by
    intro S hS
    obtain ⟨A, hAT, rfl⟩ := mem_image.mp hS
    exact Multiset.mem_toFinset.mpr (awaySide_mem (fun S hS => (hm S hS).2)
      (mem_terminalSides.mp hAT).1)
  have hlarge : ∀ S ∈ L.toFinset, large S := by
    intro S hS
    exact (hm S (Multiset.mem_toFinset.mp hS)).1
  have hsubset : ∑ S ∈ F, spare U S ≤ ∑ S ∈ L.toFinset, spare U S := by
    exact sum_le_sum_of_subset_of_nonneg hmem
      (fun S hSL _ => spare_nonneg hu (hlarge S hSL))
  have hmulti : ∑ S ∈ L.toFinset, spare U S ≤ totalSpare U L := by
    unfold totalSpare
    exact toFinset_spare_le hu L (fun S hS => (hm S hS).1)
  calc
    ∑ A ∈ terminalSides L, spare U A = ∑ S ∈ F, spare U S := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro A hAT
      exact (awaySide_spare U r A).symm
    _ ≤ ∑ S ∈ L.toFinset, spare U S := hsubset
    _ ≤ totalSpare U L := hmulti

/-- A budget below two makes every terminal shore neutral. -/
theorem terminal_sides_neutral (hu : TripleWeights U) {k : ℕ} (hk : 0 < k)
    (r : V) (q : V → ℕ) (L : Multiset (Finset V))
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (ht : 3 ≤ (terminalSides L).card)
    (hZ : weigh U (triError k q (lengthSum L)) + totalSpare U L < 2) :
    ∀ A, terminalSide L A → ∀ i ∈ A, k ∣ q i := by
  intro A hA
  by_contra hn
  have hlarge : large A := splitSide_large (fun S hS => (hm S hS).1) hA.1
  have hcharge := charged_tip hu hk q (lengthSum L) (length_symm L) he A hlarge
    (fun i hi j hj => terminal_row hA hi hj) hn
  have hAT : A ∈ terminalSides L := mem_terminalSides.mpr hA
  have hsingle : spare U A ≤ ∑ B ∈ terminalSides L, spare U B := by
    apply single_le_sum
    · intro B hBT
      exact spare_nonneg hu
        (splitSide_large (fun S hS => (hm S hS).1) (mem_terminalSides.mp hBT).1)
    · exact hAT
  have hsum := terminal_spare_le hu hm ht
  linarith

omit [Fintype V] in
private theorem terminal_assignment_residue {T : Finset (Finset V)} {k : ℕ}
    (q : V → ℕ)
    (hdisj : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B)
    (hneutral : ∀ A ∈ T, ∀ i ∈ A, k ∣ q i)
    (i j l : V) (u v w : ℕ)
    (hleg : ∀ A ∈ T,
      (i ∈ A → j ∉ A → l ∉ A → 0 < u) ∧
      (j ∈ A → i ∉ A → l ∉ A → 0 < v) ∧
      (l ∈ A → i ∉ A → j ∉ A → 0 < w)) :
    ((residueCharge k (q i) + residueCharge k (q j) +
        residueCharge k (q l) : ℕ) : ℝ) +
        (k : ℝ) * (∑ A ∈ T, sends A i j l) ≤
      ((legCharge k u (q i) + legCharge k v (q j) +
        legCharge k w (q l) : ℕ) : ℝ) := by
  let mark (x y z : V) : ℕ :=
    (T.filter fun A => x ∈ A ∧ y ∉ A ∧ z ∉ A).card
  have hmark (x y z : V) : mark x y z ≤ 1 := by
    unfold mark
    rw [card_le_one]
    intro A hA B hB
    have hAm := mem_filter.mp hA
    have hBm := mem_filter.mp hB
    by_contra hne
    exact disjoint_left.mp (hdisj A hAm.1 B hBm.1 hne) hAm.2.1 hBm.2.1
  have pay (x y z : V) (a : ℕ)
      (hpos : ∀ A ∈ T, x ∈ A → y ∉ A → z ∉ A → 0 < a) :
      residueCharge k (q x) + k * mark x y z ≤ legCharge k a (q x) := by
    by_cases hd : k ∣ q x
    · by_cases hm : mark x y z = 0
      · simp [legCharge, residueCharge, hd, hm]
      · have hmone : mark x y z = 1 := by
          have := hmark x y z
          omega
        have hnonempty : (T.filter fun A => x ∈ A ∧ y ∉ A ∧ z ∉ A).Nonempty := by
          apply card_pos.mp
          change 0 < mark x y z
          omega
        obtain ⟨A, hA⟩ := hnonempty
        have hAm := mem_filter.mp hA
        have ha : 0 < a := hpos A hAm.1 hAm.2.1 hAm.2.2.1 hAm.2.2.2
        simp [legCharge, residueCharge, hd, ha, hmone]
    · have hm : mark x y z = 0 := Nat.eq_zero_of_not_pos fun hcardMark => by
        have hcard : 0 < (T.filter fun A => x ∈ A ∧ y ∉ A ∧ z ∉ A).card := by
          exact hcardMark
        have hnonempty : (T.filter fun A => x ∈ A ∧ y ∉ A ∧ z ∉ A).Nonempty :=
          card_pos.mp hcard
        obtain ⟨A, hA⟩ := hnonempty
        have hAm := mem_filter.mp hA
        exact hd (hneutral A hAm.1 x hAm.2.1)
      simp [legCharge, residueCharge, hd, hm]
  have hpi := pay i j l u (fun A hA => (hleg A hA).1)
  have hpj := pay j i l v (fun A hA => (hleg A hA).2.1)
  have hpl := pay l i j w (fun A hA => (hleg A hA).2.2)
  have hsends (A : Finset V) : sends A i j l =
      (if i ∈ A ∧ j ∉ A ∧ l ∉ A then 1 else 0) +
      (if j ∈ A ∧ i ∉ A ∧ l ∉ A then 1 else 0) +
        if l ∈ A ∧ i ∉ A ∧ j ∉ A then 1 else 0 := by
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> by_cases hl : l ∈ A <;>
      simp [sends, hits, hi, hj, hl]
  have hsendSum : (∑ A ∈ T, sends A i j l) =
      ((mark i j l + mark j i l + mark l i j : ℕ) : ℝ) := by
    have hbool (x y z : V) :
        (∑ A ∈ T, if x ∈ A ∧ y ∉ A ∧ z ∉ A then (1 : ℝ) else 0) =
          (mark x y z : ℝ) := by
      unfold mark
      rw [sum_boole]
    simp_rw [hsends]
    rw [sum_add_distrib, sum_add_distrib]
    rw [hbool i j l, hbool j i l, hbool l i j]
    push_cast
    ring
  have hnat :
      residueCharge k (q i) + residueCharge k (q j) + residueCharge k (q l) +
          k * (mark i j l + mark j i l + mark l i j) ≤
        legCharge k u (q i) + legCharge k v (q j) + legCharge k w (q l) := by
    calc
      _ = (residueCharge k (q i) + k * mark i j l) +
          (residueCharge k (q j) + k * mark j i l) +
          (residueCharge k (q l) + k * mark l i j) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add hpi hpj) hpl
  rw [hsendSum]
  exact_mod_cast hnat

/-- Every neutral terminal shore contributes two periods to the residue bound. -/
theorem neutral_terminal_residue (hu : TripleWeights U) {k : ℕ} (hk : 2 ≤ k)
    (r : V) (q : V → ℕ) (L : Multiset (Finset V))
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (ht : 3 ≤ (terminalSides L).card)
    (hn : ∀ A, terminalSide L A → ∀ i ∈ A, k ∣ q i) :
    3 * (∑ i, (residueCharge k (q i) : ℝ)) +
        2 * (k : ℝ) * (terminalSides L).card ≤
      4 * (L.card : ℝ) + ((k : ℝ) + 1) *
        (weigh U (triError k q (lengthSum L)) + totalSpare U L) := by
  let T := terminalSides L
  let H := fun a b c =>
    ((residueCharge k (q a) + residueCharge k (q b) + residueCharge k (q c) : ℕ) : ℝ)
  let G := ∑ A ∈ T, sends A
  let P := fun a b c =>
    (lengthSum L a b : ℝ) + lengthSum L a c + lengthSum L b c
  have hdisj : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B := by
    intro A hAT B hBT hne
    exact splitCells_disjoint
      (terminalSide_mem_splitCells (mem_terminalSides.mp hAT))
      (terminalSide_mem_splitCells (mem_terminalSides.mp hBT)) hne
  have hleg (A : Finset V) (hAT : A ∈ T) :
      ∀ i j l, i ∈ A → j ∉ A → l ∉ A → 0 < legLen L i j l := by
    intro i j l hi hj hl
    exact terminal_leg_pos (fun S hS => (hm S hS).2)
      (mem_terminalSides.mp hAT) hi hj hl
  have hpay : weigh U (H + (k : ℝ) • G) ≤
      weigh U (((1 : ℝ) / 2) • P +
        ((k : ℝ) + 1) • triError k q (lengthSum L)) := by
    refine weigh_le hu fun i j l => ?_
    simp only [H, G, P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_div,
      inv_mul_eq_div, Finset.sum_apply]
    refine le_trans (terminal_assignment_residue q hdisj
      (fun A hAT => hn A (mem_terminalSides.mp hAT)) i j l
      (legLen L i j l) (legLen L j i l) (legLen L l i j) ?_)
      (triangle_charge hk q L he i j l)
    intro A hAT
    exact ⟨hleg A hAT i j l, hleg A hAT j i l, hleg A hAT l i j⟩
  have hP : weigh U P =
      3 * objective (fun i j => (lengthSum L i j : ℝ)) (used U) :=
    weigh_perimeter hu (fun i j => (lengthSum L i j : ℝ))
  have hH : weigh U H = 3 * ∑ i, (residueCharge k (q i) : ℝ) := by
    let z := fun i => residueCharge k (q i)
    have heq : (fun a b c => (((z a + z b : ℕ) : ℝ) + (z a + z c : ℕ) +
        (z b + z c : ℕ))) = (2 : ℝ) • H := by
      funext a b c
      simp only [Pi.smul_apply, smul_eq_mul, H, z]
      push_cast
      ring
    have hw := weigh_perimeter hu (fun a b => ((z a + z b : ℕ) : ℝ))
    rw [heq, map_smul, smul_eq_mul, objective_ends hu.feasible] at hw
    linarith
  simp only [map_add, map_smul, smul_eq_mul, hH, hP] at hpay
  have hsends : 2 * ((T.card : ℕ) : ℝ) ≤ weigh U G + totalSpare U L := by
    have hs : ∑ A ∈ T, (2 : ℝ) ≤
        ∑ A ∈ T, (weigh U (sends A) + spare U A) := by
      apply sum_le_sum
      intro A hAT
      exact sends_lower hu
        (splitSide_large (fun S hS => (hm S hS).1) (mem_terminalSides.mp hAT).1)
    have hspare := terminal_spare_le hu hm ht
    simp only [sum_const, card_attach, nsmul_eq_mul, Nat.cast_ofNat, sum_add_distrib] at hs
    have hmap : (∑ A ∈ T, weigh U (sends A)) = weigh U G := by
      simp only [G, map_sum]
    rw [hmap] at hs
    linarith
  have hnn : 0 ≤ totalSpare U L :=
    totalSpare_nonneg hu L (fun S hS => (hm S hS).1)
  have hks := mul_le_mul_of_nonneg_left hsends (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  dsimp only [T] at hsends hks ⊢
  linarith only [hpay, totalSpare_price hu L, hnn, hks]

/-- A budget below one makes every terminal shore neutral and gives the full terminal bound. -/
theorem neutral_terminals (hu : TripleWeights U) {k : ℕ} (hk : 2 ≤ k)
    (r : V) (q : V → ℕ) (L : Multiset (Finset V))
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (ht : 4 ≤ (terminalSides L).card)
    (hZ : weigh U (triError k q (lengthSum L)) + totalSpare U L < 1) :
    (∀ A, terminalSide L A → ∀ i ∈ A, k ∣ q i) ∧
      3 * (∑ i, (residueCharge k (q i) : ℝ)) +
          2 * (k : ℝ) * (terminalSides L).card ≤
        4 * (L.card : ℝ) + ((k : ℝ) + 1) *
          (weigh U (triError k q (lengthSum L)) + totalSpare U L) := by
  have hneutral := terminal_sides_neutral hu (by omega : 0 < k) r q L hm he
    (by omega : 3 ≤ (terminalSides L).card) (by linarith)
  exact ⟨hneutral, neutral_terminal_residue hu hk r q L hm he (by omega) hneutral⟩

#print axioms terminal_sides_neutral
#print axioms neutral_terminal_residue
#print axioms neutral_terminals

end

end HalfCuts
