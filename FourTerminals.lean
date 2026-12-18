import EndpointThresholds
import ChargedTips
import FiveCuts

/-!
# Four terminal shores

Four disjoint terminal shores cannot occur in a denominator-five gap-four violation.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

/-- Orient a terminal shore away from the root. -/
private def rootSide (r : V) (A : Finset V) : Finset V :=
  if r ∈ A then Aᶜ else A

private theorem rootSide_mem {r : V} {L : Multiset (Finset V)}
    (hm : ∀ S ∈ L, r ∉ S) (A : Finset V) (hA : A ∈ L ∨ Aᶜ ∈ L) :
    rootSide r A ∈ L := by
  by_cases hr : r ∈ A
  · have hn : A ∉ L := fun h => hm A h hr
    simp [rootSide, hr, hA.resolve_left hn]
  · have hnc : Aᶜ ∉ L := fun h => hm Aᶜ h (mem_compl.mpr hr)
    simp [rootSide, hr, hA.resolve_right hnc]

private theorem rootSide_across (r : V) (A : Finset V) (i j : V) :
    across (rootSide r A) i j = across A i j := by
  by_cases hr : r ∈ A
  · simp [rootSide, hr, across_compl]
  · simp [rootSide, hr]

private theorem rootSide_spare (U : V → V → V → ℝ) (r : V) (A : Finset V) :
    spare U (rootSide r A) = spare U A := by
  by_cases hr : r ∈ A
  · simp [rootSide, hr, spare_compl]
  · simp [rootSide, hr]

private theorem rootSide_ne {r : V} {A B C : Finset V}
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (ha : A.Nonempty) (hc : C.Nonempty) : rootSide r A ≠ rootSide r B := by
  intro heq
  by_cases hra : r ∈ A <;> by_cases hrb : r ∈ B
  · exact Finset.disjoint_left.mp hab hra hrb
  · have hAB : Aᶜ = B := by simpa [rootSide, hra, hrb] using heq
    obtain ⟨c, hc⟩ := hc
    have hca := Finset.disjoint_left.mp hac.symm hc
    have hcb := Finset.disjoint_left.mp hbc.symm hc
    exact hcb (hAB ▸ mem_compl.mpr hca)
  · have hAB : A = Bᶜ := by simpa [rootSide, hra, hrb] using heq
    obtain ⟨c, hc⟩ := hc
    have hca := Finset.disjoint_left.mp hac.symm hc
    have hcb := Finset.disjoint_left.mp hbc.symm hc
    exact hca (hAB ▸ mem_compl.mpr hcb)
  · have hAB : A = B := by simpa [rootSide, hra, hrb] using heq
    obtain ⟨a, ha⟩ := ha
    exact Finset.disjoint_left.mp hab ha (hAB ▸ ha)

private theorem legLen_pos_of_side {r : V} {L : Multiset (Finset V)}
    (hm : ∀ S ∈ L, r ∉ S) (A : Finset V) (hA : A ∈ L ∨ Aᶜ ∈ L)
    (i j l : V) (hi : i ∈ A) (hj : j ∉ A) (hl : l ∉ A) :
    0 < legLen L i j l := by
  let S := rootSide r A
  have hS : S ∈ L := rootSide_mem hm A hA
  let R := L.erase S
  have hLR : S ::ₘ R = L := Multiset.cons_erase hS
  have htri := lengthSum_triangle R j i l
  rw [length_symm R j i] at htri
  rw [← hLR]
  unfold legLen
  rw [lengthSum_cons, lengthSum_cons, lengthSum_cons]
  have hacIJ : across S i j = 1 := by
    rw [show S = rootSide r A from rfl, rootSide_across]
    simp [across, hi, hj]
  have hacIL : across S i l = 1 := by
    rw [show S = rootSide r A from rfl, rootSide_across]
    simp [across, hi, hl]
  have hacJL : across S j l = 0 := by
    rw [show S = rootSide r A from rfl, rootSide_across]
    simp [across, hj, hl]
  rw [hacIJ, hacIL, hacJL]
  omega

private theorem four_sides_extract {r : V} {L : Multiset (Finset V)}
    (hm : ∀ S ∈ L, r ∉ S) (A B C D : Finset V)
    (ha : large A) (hb : large B) (hc : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (had : Disjoint A D)
    (hbc : Disjoint B C) (hbd : Disjoint B D) (hcd : Disjoint C D)
    (hA : A ∈ L ∨ Aᶜ ∈ L) (hB : B ∈ L ∨ Bᶜ ∈ L)
    (hC : C ∈ L ∨ Cᶜ ∈ L) (hD : D ∈ L ∨ Dᶜ ∈ L) :
    ∃ R, L = rootSide r A ::ₘ rootSide r B ::ₘ rootSide r C ::ₘ rootSide r D ::ₘ R := by
  let SA := rootSide r A
  let SB := rootSide r B
  let SC := rootSide r C
  let SD := rootSide r D
  have hSA : SA ∈ L := rootSide_mem hm A hA
  have hSB : SB ∈ L := rootSide_mem hm B hB
  have hSC : SC ∈ L := rootSide_mem hm C hC
  have hSD : SD ∈ L := rootSide_mem hm D hD
  have hAB : SA ≠ SB := rootSide_ne hab hac hbc ha.proper.1 hc.proper.1
  have hAC : SA ≠ SC := rootSide_ne hac hab hbc.symm ha.proper.1 hb.proper.1
  have hAD : SA ≠ SD := rootSide_ne had hab hbd.symm ha.proper.1 hb.proper.1
  have hBC : SB ≠ SC := rootSide_ne hbc hab.symm hac.symm hb.proper.1 ha.proper.1
  have hBD : SB ≠ SD := rootSide_ne hbd hab.symm had.symm hb.proper.1 ha.proper.1
  have hCD : SC ≠ SD := rootSide_ne hcd hac.symm had.symm hc.proper.1 ha.proper.1
  let L1 := L.erase SA
  have h1 : SA ::ₘ L1 = L := Multiset.cons_erase hSA
  have hSB1 : SB ∈ L1 := (Multiset.mem_erase_of_ne hAB.symm).2 hSB
  let L2 := L1.erase SB
  have h2 : SB ::ₘ L2 = L1 := Multiset.cons_erase hSB1
  have hSC2 : SC ∈ L2 := (Multiset.mem_erase_of_ne hBC.symm).2
    ((Multiset.mem_erase_of_ne hAC.symm).2 hSC)
  let L3 := L2.erase SC
  have h3 : SC ::ₘ L3 = L2 := Multiset.cons_erase hSC2
  have hSD3 : SD ∈ L3 := (Multiset.mem_erase_of_ne hCD.symm).2
    ((Multiset.mem_erase_of_ne hBD.symm).2
      ((Multiset.mem_erase_of_ne hAD.symm).2 hSD))
  let R := L3.erase SD
  have h4 : SD ::ₘ R = L3 := Multiset.cons_erase hSD3
  refine ⟨R, ?_⟩
  rw [← h1, ← h2, ← h3, ← h4]

private theorem three_sides_extract {r : V} {L : Multiset (Finset V)}
    (hm : ∀ S ∈ L, r ∉ S) (A B C : Finset V)
    (ha : large A) (hb : large B) (hc : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hA : A ∈ L ∨ Aᶜ ∈ L) (hB : B ∈ L ∨ Bᶜ ∈ L)
    (hC : C ∈ L ∨ Cᶜ ∈ L) :
    ∃ R, L = rootSide r A ::ₘ rootSide r B ::ₘ rootSide r C ::ₘ R := by
  let SA := rootSide r A
  let SB := rootSide r B
  let SC := rootSide r C
  have hSA : SA ∈ L := rootSide_mem hm A hA
  have hSB : SB ∈ L := rootSide_mem hm B hB
  have hSC : SC ∈ L := rootSide_mem hm C hC
  have hAB : SA ≠ SB := rootSide_ne hab hac hbc ha.proper.1 hc.proper.1
  have hAC : SA ≠ SC := rootSide_ne hac hab hbc.symm ha.proper.1 hb.proper.1
  have hBC : SB ≠ SC := rootSide_ne hbc hab.symm hac.symm hb.proper.1 ha.proper.1
  let L1 := L.erase SA
  have h1 : SA ::ₘ L1 = L := Multiset.cons_erase hSA
  have hSB1 : SB ∈ L1 := (Multiset.mem_erase_of_ne hAB.symm).2 hSB
  let L2 := L1.erase SB
  have h2 : SB ::ₘ L2 = L1 := Multiset.cons_erase hSB1
  have hSC2 : SC ∈ L2 := (Multiset.mem_erase_of_ne hBC.symm).2
    ((Multiset.mem_erase_of_ne hAC.symm).2 hSC)
  let R := L2.erase SC
  have h3 : SC ::ₘ R = L2 := Multiset.cons_erase hSC2
  refine ⟨R, ?_⟩
  rw [← h1, ← h2, ← h3]

/-- Three neutral sides can use the existing three-terminal residue bound. -/
theorem three_side_terminal_residue (hu : TripleWeights U) {k : ℕ} (hk : 2 ≤ k)
    (r : V) (q : V → ℕ) (L : Multiset (Finset V))
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (A B C : Finset V) (ha : large A) (hb : large B) (hc : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hA : A ∈ L ∨ Aᶜ ∈ L) (hB : B ∈ L ∨ Bᶜ ∈ L)
    (hC : C ∈ L ∨ Cᶜ ∈ L)
    (hna : ∀ i ∈ A, k ∣ q i) (hnb : ∀ i ∈ B, k ∣ q i)
    (hnc : ∀ i ∈ C, k ∣ q i) :
    3 * (∑ i, (residueCharge k (q i) : ℝ)) + 6 * k ≤
      4 * (L.card : ℝ) + ((k : ℝ) + 1) *
        (weigh U (triError k q (lengthSum L)) + totalSpare U L) := by
  obtain ⟨R, hLR⟩ := three_sides_extract (fun S hS => (hm S hS).2)
    A B C ha hb hc hab hac hbc hA hB hC
  have hR : ∀ S ∈ R, large S := by
    intro S hS
    exact (hm S (hLR ▸ by simp [hS])).1
  have hcard : L.card = R.card + 3 := by rw [hLR]; simp
  have hdist (i j : V) : lengthSum L i j =
      across A i j + across B i j + across C i j + lengthSum R i j := by
    rw [hLR, lengthSum_cons, lengthSum_cons, lengthSum_cons,
      rootSide_across r A, rootSide_across r B, rootSide_across r C]
    omega
  exact three_terminal_residue hu hk q L he ha hb hc hab hac hbc hR hcard hdist hna hnb hnc

omit [Fintype V] in
private theorem four_tip_assignment_residue {A B C D : Finset V} {k : ℕ}
    (q : V → ℕ)
    (hab : Disjoint A B) (hac : Disjoint A C) (had : Disjoint A D)
    (hbc : Disjoint B C) (hbd : Disjoint B D) (hcd : Disjoint C D)
    (ha : ∀ i ∈ A, k ∣ q i) (hb : ∀ i ∈ B, k ∣ q i)
    (hc : ∀ i ∈ C, k ∣ q i) (hd : ∀ i ∈ D, k ∣ q i)
    (i j l : V) (u v w : ℕ)
    (hleg : ∀ S ∈ ({A, B, C, D} : Finset (Finset V)),
      (i ∈ S → j ∉ S → l ∉ S → 0 < u) ∧
      (j ∈ S → i ∉ S → l ∉ S → 0 < v) ∧
      (l ∈ S → i ∉ S → j ∉ S → 0 < w)) :
    ((residueCharge k (q i) + residueCharge k (q j) +
        residueCharge k (q l) : ℕ) : ℝ) +
        (k : ℝ) * (sends A i j l + sends B i j l + sends C i j l + sends D i j l) ≤
      ((legCharge k u (q i) + legCharge k v (q j) + legCharge k w (q l) : ℕ) : ℝ) := by
  let mark (x y z : V) : ℕ :=
    (if x ∈ A ∧ y ∉ A ∧ z ∉ A then 1 else 0) +
    (if x ∈ B ∧ y ∉ B ∧ z ∉ B then 1 else 0) +
    (if x ∈ C ∧ y ∉ C ∧ z ∉ C then 1 else 0) +
      if x ∈ D ∧ y ∉ D ∧ z ∉ D then 1 else 0
  have hmark (x y z : V) : mark x y z ≤ 1 := by
    by_cases h₁ : x ∈ A ∧ y ∉ A ∧ z ∉ A
    · have hnB : ¬(x ∈ B ∧ y ∉ B ∧ z ∉ B) := fun h =>
        Finset.disjoint_left.mp hab h₁.1 h.1
      have hnC : ¬(x ∈ C ∧ y ∉ C ∧ z ∉ C) := fun h =>
        Finset.disjoint_left.mp hac h₁.1 h.1
      have hnD : ¬(x ∈ D ∧ y ∉ D ∧ z ∉ D) := fun h =>
        Finset.disjoint_left.mp had h₁.1 h.1
      simp [mark, h₁, hnB, hnC, hnD]
    · by_cases h₂ : x ∈ B ∧ y ∉ B ∧ z ∉ B
      · have hnC : ¬(x ∈ C ∧ y ∉ C ∧ z ∉ C) := fun h =>
          Finset.disjoint_left.mp hbc h₂.1 h.1
        have hnD : ¬(x ∈ D ∧ y ∉ D ∧ z ∉ D) := fun h =>
          Finset.disjoint_left.mp hbd h₂.1 h.1
        simp [mark, h₁, h₂, hnC, hnD]
      · by_cases h₃ : x ∈ C ∧ y ∉ C ∧ z ∉ C
        · have hnD : ¬(x ∈ D ∧ y ∉ D ∧ z ∉ D) := fun h =>
            Finset.disjoint_left.mp hcd h₃.1 h.1
          simp [mark, h₁, h₂, h₃, hnD]
        · by_cases h₄ : x ∈ D ∧ y ∉ D ∧ z ∉ D
          · simp [mark, h₁, h₂, h₃, h₄]
          · simp [mark, h₁, h₂, h₃, h₄]
  have pay (x y z : V) (a : ℕ)
      (hA : x ∈ A → y ∉ A → z ∉ A → 0 < a)
      (hB : x ∈ B → y ∉ B → z ∉ B → 0 < a)
      (hC : x ∈ C → y ∉ C → z ∉ C → 0 < a)
      (hD : x ∈ D → y ∉ D → z ∉ D → 0 < a) :
      residueCharge k (q x) + k * mark x y z ≤ legCharge k a (q x) := by
    by_cases hdiv : k ∣ q x
    · by_cases hm : mark x y z = 0
      · simp [legCharge, residueCharge, hdiv, hm]
      · have hmone : mark x y z = 1 := by have := hmark x y z; omega
        have hpos : 0 < a := by
          by_cases h₁ : x ∈ A ∧ y ∉ A ∧ z ∉ A
          · exact hA h₁.1 h₁.2.1 h₁.2.2
          by_cases h₂ : x ∈ B ∧ y ∉ B ∧ z ∉ B
          · exact hB h₂.1 h₂.2.1 h₂.2.2
          by_cases h₃ : x ∈ C ∧ y ∉ C ∧ z ∉ C
          · exact hC h₃.1 h₃.2.1 h₃.2.2
          by_cases h₄ : x ∈ D ∧ y ∉ D ∧ z ∉ D
          · exact hD h₄.1 h₄.2.1 h₄.2.2
          simp [mark, h₁, h₂, h₃, h₄] at hm
        simp [legCharge, residueCharge, hdiv, hpos, hmone]
    · have hm : mark x y z = 0 := by
        by_cases h₁ : x ∈ A ∧ y ∉ A ∧ z ∉ A
        · exact (hdiv (ha x h₁.1)).elim
        by_cases h₂ : x ∈ B ∧ y ∉ B ∧ z ∉ B
        · exact (hdiv (hb x h₂.1)).elim
        by_cases h₃ : x ∈ C ∧ y ∉ C ∧ z ∉ C
        · exact (hdiv (hc x h₃.1)).elim
        by_cases h₄ : x ∈ D ∧ y ∉ D ∧ z ∉ D
        · exact (hdiv (hd x h₄.1)).elim
        simp [mark, h₁, h₂, h₃, h₄]
      simp [legCharge, residueCharge, hdiv, hm]
  have hA := hleg A (by simp)
  have hB := hleg B (by simp)
  have hC := hleg C (by simp)
  have hD := hleg D (by simp)
  have hpi := pay i j l u hA.1 hB.1 hC.1 hD.1
  have hpj := pay j i l v hA.2.1 hB.2.1 hC.2.1 hD.2.1
  have hpl := pay l i j w hA.2.2 hB.2.2 hC.2.2 hD.2.2
  have hsends (S : Finset V) : sends S i j l =
      (if i ∈ S ∧ j ∉ S ∧ l ∉ S then 1 else 0) +
      (if j ∈ S ∧ i ∉ S ∧ l ∉ S then 1 else 0) +
        if l ∈ S ∧ i ∉ S ∧ j ∉ S then 1 else 0 := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hl : l ∈ S <;>
      simp [sends, hits, hi, hj, hl]
  have hsendSum : sends A i j l + sends B i j l + sends C i j l + sends D i j l =
      ((mark i j l + mark j i l + mark l i j : ℕ) : ℝ) := by
    rw [hsends A, hsends B, hsends C, hsends D]
    unfold mark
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

/-- Four neutral terminal shores and all leaf residues have a joint charge bound. -/
theorem four_terminal_residue (hu : TripleWeights U) {k : ℕ} (hk : 2 ≤ k)
    (r : V) (q : V → ℕ) (L : Multiset (Finset V))
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (A B C D : Finset V) (ha : large A) (hb : large B) (hc : large C) (hd : large D)
    (hab : Disjoint A B) (hac : Disjoint A C) (had : Disjoint A D)
    (hbc : Disjoint B C) (hbd : Disjoint B D) (hcd : Disjoint C D)
    (hA : A ∈ L ∨ Aᶜ ∈ L) (hB : B ∈ L ∨ Bᶜ ∈ L)
    (hC : C ∈ L ∨ Cᶜ ∈ L) (hD : D ∈ L ∨ Dᶜ ∈ L)
    (hna : ∀ i ∈ A, k ∣ q i) (hnb : ∀ i ∈ B, k ∣ q i)
    (hnc : ∀ i ∈ C, k ∣ q i) (hnd : ∀ i ∈ D, k ∣ q i) :
    3 * (∑ i, (residueCharge k (q i) : ℝ)) + 8 * k ≤
      4 * (L.card : ℝ) + ((k : ℝ) + 1) *
        (weigh U (triError k q (lengthSum L)) + totalSpare U L) := by
  let H := fun a b c =>
    ((residueCharge k (q a) + residueCharge k (q b) + residueCharge k (q c) : ℕ) : ℝ)
  let G := sends A + sends B + sends C + sends D
  let P := fun a b c =>
    (lengthSum L a b : ℝ) + lengthSum L a c + lengthSum L b c
  have hleg (S : Finset V) (hS : S ∈ ({A, B, C, D} : Finset (Finset V))) :
      ∀ i j l, i ∈ S → j ∉ S → l ∉ S → 0 < legLen L i j l := by
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with hS | hS | hS | hS
    · subst S
      exact fun i j l => legLen_pos_of_side (fun S hS => (hm S hS).2) A hA i j l
    · subst S
      exact fun i j l => legLen_pos_of_side (fun S hS => (hm S hS).2) B hB i j l
    · subst S
      exact fun i j l => legLen_pos_of_side (fun S hS => (hm S hS).2) C hC i j l
    · subst S
      exact fun i j l => legLen_pos_of_side (fun S hS => (hm S hS).2) D hD i j l
  have hpay : weigh U (H + (k : ℝ) • G) ≤
      weigh U (((1 : ℝ) / 2) • P + ((k : ℝ) + 1) • triError k q (lengthSum L)) := by
    refine weigh_le hu fun i j l => ?_
    simp only [H, G, P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_div,
      inv_mul_eq_div]
    refine le_trans (four_tip_assignment_residue q hab hac had hbc hbd hcd
      hna hnb hnc hnd i j l (legLen L i j l) (legLen L j i l) (legLen L l i j) ?_)
      (triangle_charge hk q L he i j l)
    exact fun S hS => ⟨hleg S hS i j l, hleg S hS j i l, hleg S hS l i j⟩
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
  obtain ⟨R, hLR⟩ := four_sides_extract (fun S hS => (hm S hS).2) A B C D
    ha hb hc hab hac had hbc hbd hcd hA hB hC hD
  have hspare : spare U A + spare U B + spare U C + spare U D ≤ totalSpare U L := by
    rw [hLR]
    simp only [totalSpare, Multiset.map_cons, Multiset.sum_cons]
    rw [rootSide_spare U r A, rootSide_spare U r B, rootSide_spare U r C,
      rootSide_spare U r D]
    have hR : 0 ≤ totalSpare U R := by
      apply Multiset.sum_nonneg
      intro z hz
      obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hz
      exact spare_nonneg hu (hm S (hLR ▸ by simp [hS])).1
    change 0 ≤ (R.map (spare U)).sum at hR
    linarith
  have hsendA := sends_lower hu ha
  have hsendB := sends_lower hu hb
  have hsendC := sends_lower hu hc
  have hsendD := sends_lower hu hd
  have hsends : 8 ≤ weigh U G + totalSpare U L := by
    simp only [G, map_add]
    linarith
  have hnn : 0 ≤ totalSpare U L := by
    linarith [hspare, spare_nonneg hu ha, spare_nonneg hu hb,
      spare_nonneg hu hc, spare_nonneg hu hd]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hks := mul_le_mul_of_nonneg_left hsends hk0
  push_cast at hks
  linarith only [hpay, totalSpare_price hu L, hnn, hks]

#print axioms four_terminal_residue

/-- A denominator-five gap-four violation has no four disjoint terminal shores. -/
theorem no_four_terminals (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice 5 q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ 5 : ℕ) : ℝ))
    (hgap : 5 * ((L.card + ∑ i, q i) ⌈/⌉ 5) -
      (L.card + ∑ i, q i) = 4)
    (hmass : 26 ≤ L.card + fiveResidueMass q)
    (A B C D : Finset V) (ha : large A) (hb : large B) (hc : large C) (hd : large D)
    (hab : Disjoint A B) (hac : Disjoint A C) (had : Disjoint A D)
    (hbc : Disjoint B C) (hbd : Disjoint B D) (hcd : Disjoint C D)
    (hA : A ∈ L ∨ Aᶜ ∈ L) (hB : B ∈ L ∨ Bᶜ ∈ L)
    (hC : C ∈ L ∨ Cᶜ ∈ L) (hD : D ∈ L ∨ Dᶜ ∈ L)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, lengthSum L i j = 0)
    (hb0 : ∀ i ∈ B, ∀ j ∈ B, lengthSum L i j = 0)
    (hc0 : ∀ i ∈ C, ∀ j ∈ C, lengthSum L i j = 0)
    (hd0 : ∀ i ∈ D, ∀ j ∈ D, lengthSum L i j = 0) : False := by
  classical
  let Z := weigh U (triError 5 q (lengthSum L)) + totalSpare U L
  have hrow (X : Finset V) (h0 : ∀ i ∈ X, ∀ j ∈ X, lengthSum L i j = 0) :
      ∀ i ∈ X, ∀ j ∈ X,
        lengthSum L i j = 0 ∧ ∀ v, lengthSum L i v = lengthSum L j v := by
    intro i hi j hj
    refine ⟨h0 i hi j hj, fun v => ?_⟩
    have h₁ := lengthSum_triangle L i j v
    have h₂ := lengthSum_triangle L j i v
    rw [h0 i hi j hj, zero_add] at h₁
    rw [length_symm L j i, h0 i hi j hj, zero_add] at h₂
    omega
  have ha0' := hrow A ha0
  have hb0' := hrow B hb0
  have hc0' := hrow C hc0
  have hd0' := hrow D hd0
  obtain ⟨R, hLR⟩ := four_sides_extract (fun S hS => (hm S hS).2) A B C D
    ha hb hc hab hac had hbc hbd hcd hA hB hC hD
  let P := rootSide r D ::ₘ R
  have hP : ∀ S ∈ P, large S := by
    intro S hS
    apply (hm S ?_).1
    rw [hLR]
    simp only [Multiset.mem_cons]
    simp only [P, Multiset.mem_cons] at hS
    rcases hS with hS | hS
    · exact Or.inr (Or.inr (Or.inr (Or.inl hS)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hS)))
  have hcard : L.card = P.card + 3 := by rw [hLR]; simp [P]
  have hdist (i j : V) : lengthSum L i j =
      across A i j + across B i j + across C i j + lengthSum P i j := by
    dsimp only [P]
    rw [hLR, lengthSum_cons, lengthSum_cons, lengthSum_cons, lengthSum_cons,
      rootSide_across r A, rootSide_across r B, rootSide_across r C]
    omega
  have hthreshold := endpoint_threshold_bound hu hn q L
    (fun S hS => (hm S hS).1.proper) he hbad hgap
  have hpatterns := five_residue_patterns_of_violation hu q L he hbad hgap
    ha hb hc hab hac hbc hP hcard hdist ha0' hb0' hc0' hmass hthreshold
  have hbudget₀ := triangle_budget hu (by decide : 0 < 5) q L he hbad
  have hbudget : Z + L.card < 12 := by
    dsimp only [Z]
    rw [hgap] at hbudget₀
    norm_num at hbudget₀ ⊢
    exact hbudget₀
  have hspare : spare U A + spare U B + spare U C + spare U D ≤ totalSpare U L := by
    rw [hLR]
    simp only [totalSpare, Multiset.map_cons, Multiset.sum_cons]
    rw [rootSide_spare U r A, rootSide_spare U r B, rootSide_spare U r C,
      rootSide_spare U r D]
    have hR : 0 ≤ (R.map (spare U)).sum := by
      apply Multiset.sum_nonneg
      intro z hz
      obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hz
      exact spare_nonneg hu (hm S (hLR ▸ by simp [hS])).1
    linarith
  have hspareD : spare U D ≤ totalSpare U L := by
    linarith [hspare, spare_nonneg hu ha, spare_nonneg hu hb, spare_nonneg hu hc]
  have hspareAD : spare U A + spare U D ≤ totalSpare U L := by
    linarith [hspare, spare_nonneg hu hb, spare_nonneg hu hc]
  have hspareBD : spare U B + spare U D ≤ totalSpare U L := by
    linarith [hspare, spare_nonneg hu ha, spare_nonneg hu hc]
  have hspareCD : spare U C + spare U D ≤ totalSpare U L := by
    linarith [hspare, spare_nonneg hu ha, spare_nonneg hu hb]
  have hsingle (X : Finset V) (hx : large X) (hSX : spare U X ≤ totalSpare U L)
      (hx0 : ∀ i ∈ X, ∀ j ∈ X,
        lengthSum L i j = 0 ∧ ∀ v, lengthSum L i v = lengthSum L j v)
      (hnx : ¬∀ i ∈ X, 5 ∣ q i) : 2 ≤ Z := by
    have ht := charged_tip hu (by decide : 0 < 5) q (lengthSum L)
      (length_symm L) he X hx hx0 hnx
    dsimp only [Z]
    linarith
  have hdouble (X Y : Finset V) (hx : large X) (hy : large Y)
      (hxy : Disjoint X Y) (hSXY : spare U X + spare U Y ≤ totalSpare U L)
      (hx0 : ∀ i ∈ X, ∀ j ∈ X,
        lengthSum L i j = 0 ∧ ∀ v, lengthSum L i v = lengthSum L j v)
      (hy0 : ∀ i ∈ Y, ∀ j ∈ Y,
        lengthSum L i j = 0 ∧ ∀ v, lengthSum L i v = lengthSum L j v)
      (hnx : ¬∀ i ∈ X, 5 ∣ q i) (hny : ¬∀ i ∈ Y, 5 ∣ q i) : 4 ≤ Z := by
    have ht := charged_tips hu (by decide : 0 < 5) q (lengthSum L)
      (length_symm L) he X Y hx hy hxy hx0 hy0 hnx hny
    dsimp only [Z]
    linarith
  have hsum : (∑ i, (residueCharge 5 (q i) : ℝ)) =
      (fiveResidueCharge q : ℝ) := by simp [fiveResidueCharge]
  rcases hpatterns with h9 | h10 | h11
  · obtain ⟨hm9, hρ, _, hcount⟩ := h9
    have hcases :
        (¬(∀ i ∈ A, 5 ∣ q i) ∧ (∀ i ∈ B, 5 ∣ q i) ∧ (∀ i ∈ C, 5 ∣ q i)) ∨
        ((∀ i ∈ A, 5 ∣ q i) ∧ ¬(∀ i ∈ B, 5 ∣ q i) ∧ (∀ i ∈ C, 5 ∣ q i)) ∨
        ((∀ i ∈ A, 5 ∣ q i) ∧ (∀ i ∈ B, 5 ∣ q i) ∧ ¬(∀ i ∈ C, 5 ∣ q i)) := by
      by_cases hna : ∀ i ∈ A, 5 ∣ q i
      · by_cases hnb : ∀ i ∈ B, 5 ∣ q i
        · by_cases hnc : ∀ i ∈ C, 5 ∣ q i
          · have hz : nonneutralTipCount 5 q A B C = 0 := by
              simp only [nonneutralTipCount, if_pos hna, if_pos hnb, if_pos hnc,
                add_zero]
            omega
          · exact Or.inr (Or.inr ⟨hna, hnb, hnc⟩)
        · by_cases hnc : ∀ i ∈ C, 5 ∣ q i
          · exact Or.inr (Or.inl ⟨hna, hnb, hnc⟩)
          · simp [nonneutralTipCount, hna, hnb, hnc] at hcount
      · by_cases hnb : ∀ i ∈ B, 5 ∣ q i
        · by_cases hnc : ∀ i ∈ C, 5 ∣ q i
          · exact Or.inl ⟨hna, hnb, hnc⟩
          · simp [nonneutralTipCount, hna, hnb, hnc] at hcount
        · by_cases hnc : ∀ i ∈ C, 5 ∣ q i
          · have hz : nonneutralTipCount 5 q A B C = 2 := by
              simp only [nonneutralTipCount, if_neg hna, if_neg hnb, if_pos hnc,
                add_zero]
            omega
          · simp [nonneutralTipCount, hna, hnb, hnc] at hcount
    have hnd : ∀ i ∈ D, 5 ∣ q i := by
      by_cases hnd : ∀ i ∈ D, 5 ∣ q i
      · exact hnd
      · exfalso
        rcases hcases with hna | hnb | hnc
        · have hz := hdouble A D ha hd had hspareAD ha0' hd0' hna.1 hnd
          rw [hm9] at hbudget
          norm_num at hbudget
          linarith
        · have hz := hdouble B D hb hd hbd hspareBD hb0' hd0' hnb.2.1 hnd
          rw [hm9] at hbudget
          norm_num at hbudget
          linarith
        · have hz := hdouble C D hc hd hcd hspareCD hc0' hd0' hnc.2.2 hnd
          rw [hm9] at hbudget
          norm_num at hbudget
          linarith
    rcases hcases with hna | hnb | hnc
    · have ht := three_side_terminal_residue hu (by decide : 2 ≤ 5) r q L hm he
        B C D hb hc hd hbc hbd hcd hB hC hD hna.2.1 hna.2.2 hnd
      rw [hsum, hρ, hm9] at ht
      rw [hm9] at hbudget
      norm_num at ht hbudget
      change 54 ≤ 36 + 6 * Z at ht
      linarith
    · have ht := three_side_terminal_residue hu (by decide : 2 ≤ 5) r q L hm he
        A C D ha hc hd hac had hcd hA hC hD hnb.1 hnb.2.2 hnd
      rw [hsum, hρ, hm9] at ht
      rw [hm9] at hbudget
      norm_num at ht hbudget
      change 54 ≤ 36 + 6 * Z at ht
      linarith
    · have ht := three_side_terminal_residue hu (by decide : 2 ≤ 5) r q L hm he
        A B D ha hb hd hab had hbd hA hB hD hnc.1 hnc.2.1 hnd
      rw [hsum, hρ, hm9] at ht
      rw [hm9] at hbudget
      norm_num at ht hbudget
      change 54 ≤ 36 + 6 * Z at ht
      linarith
  · obtain ⟨hm10, hρ, _, hcount⟩ := h10
    have hnabc : (∀ i ∈ A, 5 ∣ q i) ∧ (∀ i ∈ B, 5 ∣ q i) ∧
        (∀ i ∈ C, 5 ∣ q i) := by
      have hna : ∀ i ∈ A, 5 ∣ q i := by
        by_cases hna : ∀ i ∈ A, 5 ∣ q i
        · exact hna
        · simp [nonneutralTipCount, hna] at hcount
      have hnb : ∀ i ∈ B, 5 ∣ q i := by
        by_cases hnb : ∀ i ∈ B, 5 ∣ q i
        · exact hnb
        · simp [nonneutralTipCount, hnb] at hcount
      have hnc : ∀ i ∈ C, 5 ∣ q i := by
        by_cases hnc : ∀ i ∈ C, 5 ∣ q i
        · exact hnc
        · simp [nonneutralTipCount, hnc] at hcount
      exact ⟨hna, hnb, hnc⟩
    have hnd : ∀ i ∈ D, 5 ∣ q i := by
      by_cases hnd : ∀ i ∈ D, 5 ∣ q i
      · exact hnd
      · have hz := hsingle D hd hspareD hd0' hnd
        rw [hm10] at hbudget
        norm_num at hbudget
        linarith
    have ht := four_terminal_residue hu (by decide : 2 ≤ 5) r q L hm he
      A B C D ha hb hc hd hab hac had hbc hbd hcd hA hB hC hD
      hnabc.1 hnabc.2.1 hnabc.2.2 hnd
    rw [hsum, hρ, hm10] at ht
    rw [hm10] at hbudget
    norm_num at ht hbudget
    change 52 ≤ 40 + 6 * Z at ht
    linarith
  · obtain ⟨hm11, hρ, _, hcount⟩ := h11
    have hnabc : (∀ i ∈ A, 5 ∣ q i) ∧ (∀ i ∈ B, 5 ∣ q i) ∧
        (∀ i ∈ C, 5 ∣ q i) := by
      have hna : ∀ i ∈ A, 5 ∣ q i := by
        by_cases hna : ∀ i ∈ A, 5 ∣ q i
        · exact hna
        · simp [nonneutralTipCount, hna] at hcount
      have hnb : ∀ i ∈ B, 5 ∣ q i := by
        by_cases hnb : ∀ i ∈ B, 5 ∣ q i
        · exact hnb
        · simp [nonneutralTipCount, hnb] at hcount
      have hnc : ∀ i ∈ C, 5 ∣ q i := by
        by_cases hnc : ∀ i ∈ C, 5 ∣ q i
        · exact hnc
        · simp [nonneutralTipCount, hnc] at hcount
      exact ⟨hna, hnb, hnc⟩
    have hnd : ∀ i ∈ D, 5 ∣ q i := by
      by_cases hnd : ∀ i ∈ D, 5 ∣ q i
      · exact hnd
      · have hz := hsingle D hd hspareD hd0' hnd
        rw [hm11] at hbudget
        norm_num at hbudget
        linarith
    have ht := four_terminal_residue hu (by decide : 2 ≤ 5) r q L hm he
      A B C D ha hb hc hd hab hac had hbc hbd hcd hA hB hC hD
      hnabc.1 hnabc.2.1 hnabc.2.2 hnd
    rw [hsum, hρ, hm11] at ht
    rw [hm11] at hbudget
    norm_num at ht hbudget
    change 55 ≤ 44 + 6 * Z at ht
    linarith

#print axioms three_side_terminal_residue
#print axioms no_four_terminals

end

end HalfCuts
