import TerminalBudget
import SplitUncross

/-!
# Even terminal shores

A small parity budget selects two even terminal shores from a branching split family.
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem orient_pair (r : V) (A B : Finset V)
    (h : Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) :
    let f := fun S : Finset V ↦ if r ∈ S then Sᶜ else S
    Disjoint (f A) (f B) ∨ f A ⊆ f B ∨ f B ⊆ f A := by
  intro f
  by_cases hrA : r ∈ A <;> by_cases hrB : r ∈ B
  · simp only [f, if_pos hrA, if_pos hrB]
    rcases h with h | h | h
    · exact (Finset.disjoint_left.mp h hrA hrB).elim
    · exact Or.inr (Or.inr (Finset.compl_subset_compl.mpr h))
    · exact Or.inr (Or.inl (Finset.compl_subset_compl.mpr h))
  · simp only [f, if_pos hrA, if_neg hrB]
    rcases h with h | h | h
    · exact Or.inr (Or.inr (fun x hx ↦ Finset.mem_compl.mpr
        (fun hxA ↦ Finset.disjoint_left.mp h hxA hx)))
    · exact (hrB (h hrA)).elim
    · exact Or.inl (Finset.disjoint_left.mpr fun x hxA hxB ↦
        Finset.mem_compl.mp hxA (h hxB))
  · simp only [f, if_neg hrA, if_pos hrB]
    rcases h with h | h | h
    · exact Or.inr (Or.inl (fun x hx ↦ Finset.mem_compl.mpr
        (fun hxB ↦ Finset.disjoint_left.mp h hx hxB)))
    · exact Or.inl (Finset.disjoint_left.mpr fun x hxA hxB ↦
        Finset.mem_compl.mp hxB (h hxA))
    · exact (hrA (h hrB)).elim
  · simpa only [f, if_neg hrA, if_neg hrB] using h

private theorem orient_large_laminar (r : V) (K : Multiset (Finset V))
    (hlarge : ∀ S ∈ K, large S)
    (hlam : ∀ S ∈ K, ∀ T ∈ K, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) :
    ∃ M : Multiset (Finset V), M.card = K.card ∧
      (∀ S ∈ M, large S ∧ r ∉ S) ∧
      (∀ S ∈ M, ∀ T ∈ M, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
      lengthSum M = lengthSum K := by
  let f := fun S : Finset V ↦ if r ∈ S then Sᶜ else S
  let M := K.map f
  refine ⟨M, Multiset.card_map _ _, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := Multiset.mem_map.mp hS
    have ht := hlarge T hT
    by_cases hrT : r ∈ T
    · simp only [f, if_pos hrT]
      exact ⟨⟨ht.2, by simpa using ht.1⟩, by simpa using hrT⟩
    · simp only [f, if_neg hrT]
      exact ⟨ht, hrT⟩
  · intro S hS T hT
    obtain ⟨A, hA, rfl⟩ := Multiset.mem_map.mp hS
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hT
    exact orient_pair r A B (hlam A hA B hB)
  · funext a b
    unfold M lengthSum
    rw [Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro S _
    by_cases hrS : r ∈ S <;> simp [f, hrS, across_compl]

omit [Fintype V] in
private theorem terminal_zero (R : Multiset (Finset V)) (X : Finset V)
    (hterm : ∀ S ∈ R, X ⊆ S ∨ Disjoint X S) :
    ∀ i ∈ X, ∀ j ∈ X, lengthSum R i j = 0 := by
  intro i hi j hj
  unfold lengthSum
  apply Multiset.sum_eq_zero
  intro n hn
  obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hn
  rcases hterm S hS with h | h
  · simp [across, h hi, h hj]
  · have hiS : i ∉ S := fun hiS ↦ Finset.disjoint_left.mp h hi hiS
    have hjS : j ∉ S := fun hjS ↦ Finset.disjoint_left.mp h hj hjS
    simp [across, hiS, hjS]

private theorem union_odd_sum {q : V → ℕ} {A B C : Finset V}
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (ha : ∀ i ∈ A, q i % 2 = 1) (hb : ∀ i ∈ B, q i % 2 = 1)
    (hc : ∀ i ∈ C, q i % 2 = 1)
    (hca : 2 ≤ A.card) (hcb : 2 ≤ B.card) (hcc : 2 ≤ C.card) :
    6 ≤ ∑ i, q i % 2 := by
  let S := A ∪ B ∪ C
  have hsum : (∑ i ∈ S, q i % 2) = S.card := by
    calc
      (∑ i ∈ S, q i % 2) = ∑ i ∈ S, 1 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [S, Finset.mem_union] at hi
        rcases hi with (hi | hi) | hi
        · exact ha i hi
        · exact hb i hi
        · exact hc i hi
      _ = S.card := by simp
  have hcard : S.card = A.card + B.card + C.card := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac, hbc⟩),
      Finset.card_union_of_disjoint hab]
  have hle : (∑ i ∈ S, q i % 2) ≤ ∑ i, q i % 2 :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  rw [hsum, hcard] at hle
  omega

/-- A small parity budget leaves two even terminal shores. -/
theorem even_terminals (q : V → ℕ) (r : V) (L : Multiset (Finset V))
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hcard : 3 ≤ L.card)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hd : ∀ i j, lengthSum L i j < L.card)
    (hbudget : L.card + ∑ i, q i % 2 ≤ 7) :
    ∃ (A B : Finset V) (K : Multiset (Finset V)),
      large A ∧ large B ∧ Disjoint A B ∧
      (∀ i ∈ A ∪ B, Even (q i)) ∧
      (∃ r' : V, (∀ S ∈ K, large S ∧ r' ∉ S) ∧
        ∀ S ∈ K, ∀ T ∈ K, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
      L.card = K.card + 2 ∧
      (∀ i j, lengthSum L i j = across A i j + across B i j + lengthSum K i j) ∧
      (∀ i ∈ A, ∀ j ∈ A, lengthSum L i j = 0) ∧
      (∀ i ∈ B, ∀ j ∈ B, lengthSum L i j = 0) ∧
      (L.card = 3 → (∃ i, q i % 4 = 2) → ∃ i ∈ A ∪ B, q i % 4 = 2) := by
  obtain ⟨A, B, C, R, ha, hb, hc, hab, hac, hbc, hRlarge, hterm, hRlam, hsize, hlen⟩ :=
    terminal_splits r L hm hl hd hcard
  have hzeroA : ∀ i ∈ A, ∀ j ∈ A, lengthSum L i j = 0 := by
    intro i hi j hj
    rw [hlen]
    have hR := terminal_zero R A (fun S hS ↦ (hterm S hS).1) i hi j hj
    have hiB : i ∉ B := fun h ↦ Finset.disjoint_left.mp hab hi h
    have hjB : j ∉ B := fun h ↦ Finset.disjoint_left.mp hab hj h
    have hiC : i ∉ C := fun h ↦ Finset.disjoint_left.mp hac hi h
    have hjC : j ∉ C := fun h ↦ Finset.disjoint_left.mp hac hj h
    simp [across, hi, hj, hiB, hjB, hiC, hjC, hR]
  have hzeroB : ∀ i ∈ B, ∀ j ∈ B, lengthSum L i j = 0 := by
    intro i hi j hj
    rw [hlen]
    have hR := terminal_zero R B (fun S hS ↦ (hterm S hS).2.1) i hi j hj
    have hiA : i ∉ A := fun h ↦ Finset.disjoint_left.mp hab h hi
    have hjA : j ∉ A := fun h ↦ Finset.disjoint_left.mp hab h hj
    have hiC : i ∉ C := fun h ↦ Finset.disjoint_left.mp hbc hi h
    have hjC : j ∉ C := fun h ↦ Finset.disjoint_left.mp hbc hj h
    simp [across, hi, hj, hiA, hjA, hiC, hjC, hR]
  have hzeroC : ∀ i ∈ C, ∀ j ∈ C, lengthSum L i j = 0 := by
    intro i hi j hj
    rw [hlen]
    have hR := terminal_zero R C (fun S hS ↦ (hterm S hS).2.2) i hi j hj
    have hiA : i ∉ A := fun h ↦ Finset.disjoint_left.mp hac h hi
    have hjA : j ∉ A := fun h ↦ Finset.disjoint_left.mp hac h hj
    have hiB : i ∉ B := fun h ↦ Finset.disjoint_left.mp hbc h hi
    have hjB : j ∉ B := fun h ↦ Finset.disjoint_left.mp hbc h hj
    simp [across, hi, hj, hiA, hjA, hiB, hjB, hR]
  obtain ⟨a, haA⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) ha.1)
  obtain ⟨b, hbB⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hb.1)
  obtain ⟨c, hcC⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hc.1)
  have hparity (X : Finset V) (x : V) (hx : x ∈ X)
      (hz : ∀ i ∈ X, ∀ j ∈ X, lengthSum L i j = 0) :
      ∀ i ∈ X, q i % 2 = q x % 2 := by
    intro i hi
    have hh := he i x
    rw [Nat.even_iff] at hh
    rw [hz i hi x hx] at hh
    omega
  have hpa := hparity A a haA hzeroA
  have hpb := hparity B b hbB hzeroB
  have hpc := hparity C c hcC hzeroC
  have hsumBound : ∑ i, q i % 2 ≤ 7 - L.card := by omega
  have hallEven3 (hm3 : L.card = 3) :
      q a % 2 = 0 ∧ q b % 2 = 0 ∧ q c % 2 = 0 := by
    have hRzero : R = 0 := Multiset.card_eq_zero.mp (by omega)
    have habLen : lengthSum L a b = 2 := by
      have hbA : b ∉ A := fun hbA ↦ Finset.disjoint_left.mp hab hbA hbB
      have haB : a ∉ B := fun haB ↦ Finset.disjoint_left.mp hab haA haB
      have haC : a ∉ C := fun haC ↦ Finset.disjoint_left.mp hac haA haC
      have hbC : b ∉ C := fun hbC ↦ Finset.disjoint_left.mp hbc hbB hbC
      rw [hlen, hRzero]
      simp [lengthSum, across, haA, hbB, hbA, haB, haC, hbC]
    have hacLen : lengthSum L a c = 2 := by
      have hcA : c ∉ A := fun hcA ↦ Finset.disjoint_left.mp hac hcA hcC
      have haB : a ∉ B := fun haB ↦ Finset.disjoint_left.mp hab haA haB
      have hcB : c ∉ B := fun hcB ↦ Finset.disjoint_left.mp hbc hcB hcC
      have haC : a ∉ C := fun haC ↦ Finset.disjoint_left.mp hac haA haC
      rw [hlen, hRzero]
      simp [lengthSum, across, haA, hcC, hcA, haB, hcB, haC]
    have heab := he a b
    have heac := he a c
    rw [Nat.even_iff, habLen] at heab
    rw [Nat.even_iff, hacLen] at heac
    have hs : ¬ (q a % 2 = 1 ∧ q b % 2 = 1 ∧ q c % 2 = 1) := by
      intro ho
      have hoddA : ∀ i ∈ A, q i % 2 = 1 := fun i hi ↦ (hpa i hi).trans ho.1
      have hoddB : ∀ i ∈ B, q i % 2 = 1 := fun i hi ↦ (hpb i hi).trans ho.2.1
      have hoddC : ∀ i ∈ C, q i % 2 = 1 := fun i hi ↦ (hpc i hi).trans ho.2.2
      have := union_odd_sum hab hac hbc hoddA hoddB hoddC ha.1 hb.1 hc.1
      omega
    omega
  have htwoEven4 (hm4 : 4 ≤ L.card) :
      (q a % 2 = 0 ∧ q b % 2 = 0) ∨
      (q a % 2 = 0 ∧ q c % 2 = 0) ∨
      (q b % 2 = 0 ∧ q c % 2 = 0) := by
    have hsum3 : ∑ i, q i % 2 ≤ 3 := by omega
    have pair_odd (X Y : Finset V) (hXY : Disjoint X Y)
        (hx : 2 ≤ X.card) (hy : 2 ≤ Y.card)
        (hxo : ∀ i ∈ X, q i % 2 = 1) (hyo : ∀ i ∈ Y, q i % 2 = 1) :
        4 ≤ ∑ i, q i % 2 := by
      let S := X ∪ Y
      have hs : (∑ i ∈ S, q i % 2) = S.card := by
        calc
          (∑ i ∈ S, q i % 2) = ∑ i ∈ S, 1 := by
            apply Finset.sum_congr rfl
            intro i hi
            rcases Finset.mem_union.mp hi with hi | hi
            · exact hxo i hi
            · exact hyo i hi
          _ = S.card := by simp
      have hcS : S.card = X.card + Y.card := Finset.card_union_of_disjoint hXY
      have hle : (∑ i ∈ S, q i % 2) ≤ ∑ i, q i % 2 :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      rw [hs, hcS] at hle
      omega
    have hodd (X : Finset V) (x : V) (hx : x ∈ X)
        (hp : ∀ i ∈ X, q i % 2 = q x % 2) (ho : q x % 2 = 1) :
        ∀ i ∈ X, q i % 2 = 1 := fun i hi ↦ (hp i hi).trans ho
    have hna : q a % 2 < 2 := Nat.mod_lt _ (by decide)
    have hnb : q b % 2 < 2 := Nat.mod_lt _ (by decide)
    have hnc : q c % 2 < 2 := Nat.mod_lt _ (by decide)
    have hnAB : ¬ (q a % 2 = 1 ∧ q b % 2 = 1) := by
      intro ho
      have := pair_odd A B hab ha.1 hb.1 (hodd A a haA hpa ho.1)
        (hodd B b hbB hpb ho.2)
      omega
    have hnAC : ¬ (q a % 2 = 1 ∧ q c % 2 = 1) := by
      intro ho
      have := pair_odd A C hac ha.1 hc.1 (hodd A a haA hpa ho.1)
        (hodd C c hcC hpc ho.2)
      omega
    have hnBC : ¬ (q b % 2 = 1 ∧ q c % 2 = 1) := by
      intro ho
      have := pair_odd B C hbc hb.1 hc.1 (hodd B b hbB hpb ho.1)
        (hodd C c hcC hpc ho.2)
      omega
    omega
  have finish (X Y Z : Finset V)
      (hx : large X) (hy : large Y) (hz : large Z)
      (hxy : Disjoint X Y)
      (hXL : ∀ i ∈ X, ∀ j ∈ X, lengthSum L i j = 0)
      (hYL : ∀ i ∈ Y, ∀ j ∈ Y, lengthSum L i j = 0)
      (hex : ∀ i ∈ X, Even (q i)) (hey : ∀ i ∈ Y, Even (q i))
      (hdecomp : ∀ i j, lengthSum L i j =
        across X i j + across Y i j + across Z i j + lengthSum R i j)
      (hZterm : ∀ S ∈ R, Z ⊆ S ∨ Disjoint Z S)
      (hextra : L.card = 3 → (∃ i, q i % 4 = 2) →
        ∃ i ∈ X ∪ Y, q i % 4 = 2) :
      ∃ K : Multiset (Finset V),
        large X ∧ large Y ∧ Disjoint X Y ∧
        (∀ i ∈ X ∪ Y, Even (q i)) ∧
        (∃ r' : V, (∀ S ∈ K, large S ∧ r' ∉ S) ∧
          ∀ S ∈ K, ∀ T ∈ K, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
        L.card = K.card + 2 ∧
        (∀ i j, lengthSum L i j = across X i j + across Y i j + lengthSum K i j) ∧
        (∀ i ∈ X, ∀ j ∈ X, lengthSum L i j = 0) ∧
        (∀ i ∈ Y, ∀ j ∈ Y, lengthSum L i j = 0) ∧
        (L.card = 3 → (∃ i, q i % 4 = 2) →
          ∃ i ∈ X ∪ Y, q i % 4 = 2) := by
    let K₀ := Z ::ₘ R
    have hKlarge : ∀ S ∈ K₀, large S := by
      intro S hS
      rcases Multiset.mem_cons.mp hS with rfl | hS
      · exact hz
      · exact hRlarge S hS
    have hKlam : ∀ S ∈ K₀, ∀ T ∈ K₀,
        Disjoint S T ∨ S ⊆ T ∨ T ⊆ S := by
      intro S hS T hT
      rcases Multiset.mem_cons.mp hS with rfl | hSR
      · rcases Multiset.mem_cons.mp hT with rfl | hTR
        · exact Or.inr (Or.inl Subset.rfl)
        · rcases hZterm T hTR with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
      · rcases Multiset.mem_cons.mp hT with rfl | hTR
        · rcases hZterm S hSR with h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h.symm
        · exact hRlam S hSR T hTR
    obtain ⟨K, hKcard, hKroot, hKlam', hKlen⟩ := orient_large_laminar r K₀ hKlarge hKlam
    refine ⟨K, hx, hy, hxy, ?_, ⟨r, hKroot, hKlam'⟩, ?_, ?_, hXL, hYL, hextra⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hex i hi
      · exact hey i hi
    · simp [hKcard, K₀]
      omega
    · intro i j
      rw [hKlen]
      simp only [K₀, lengthSum_cons]
      have := hdecomp i j
      omega
  by_cases hm3 : L.card = 3
  · obtain ⟨hea, heb, hec⟩ := hallEven3 hm3
    have heA : ∀ i ∈ A, Even (q i) := by
      intro i hi
      rw [Nat.even_iff, hpa i hi, hea]
    have heB : ∀ i ∈ B, Even (q i) := by
      intro i hi
      rw [Nat.even_iff, hpb i hi, heb]
    have heC : ∀ i ∈ C, Even (q i) := by
      intro i hi
      rw [Nat.even_iff, hpc i hi, hec]
    by_cases hw : ∃ i, q i % 4 = 2
    · obtain ⟨x, hx⟩ := hw
      have hxUnion : x ∈ A ∪ B ∪ C := by
        by_contra hn
        have hxA : x ∉ A := fun h ↦ hn (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hxB : x ∉ B := fun h ↦ hn (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hxC : x ∉ C := fun h ↦ hn (Finset.mem_union_right _ h)
        have hRzero : R = 0 := Multiset.card_eq_zero.mp (by omega)
        have hxaLen : lengthSum L x a = 1 := by
          rw [hlen, hRzero]
          simp [lengthSum, across, hxA, hxB, hxC, haA,
            Finset.disjoint_left.mp hab haA, Finset.disjoint_left.mp hac haA]
        have hh := he x a
        rw [Nat.even_iff, hxaLen] at hh
        have hqa := hpa a haA
        omega
      rcases Finset.mem_union.mp hxUnion with hxAB | hxC
      · exact ⟨A, B, finish A B C ha hb hc hab hzeroA hzeroB heA heB hlen
          (fun S hS ↦ (hterm S hS).2.2) (fun _ _ ↦ ⟨x, hxAB, hx⟩)⟩
      · exact ⟨A, C, finish A C B ha hc hb hac hzeroA hzeroC heA heC
          (fun i j ↦ by rw [hlen i j]; omega) (fun S hS ↦ (hterm S hS).2.1)
          (fun _ _ ↦ ⟨x, by simp [hxC], hx⟩)⟩
    · exact ⟨A, B, finish A B C ha hb hc hab hzeroA hzeroB heA heB hlen
        (fun S hS ↦ (hterm S hS).2.2) (fun _ h ↦ (hw h).elim)⟩
  · have hm4 : 4 ≤ L.card := by omega
    rcases htwoEven4 hm4 with hAB | hAC | hBC
    · have heA : ∀ i ∈ A, Even (q i) := by
        intro i hi; rw [Nat.even_iff, hpa i hi, hAB.1]
      have heB : ∀ i ∈ B, Even (q i) := by
        intro i hi; rw [Nat.even_iff, hpb i hi, hAB.2]
      exact ⟨A, B, finish A B C ha hb hc hab hzeroA hzeroB heA heB hlen
        (fun S hS ↦ (hterm S hS).2.2) (fun h ↦ (hm3 h).elim)⟩
    · have heA : ∀ i ∈ A, Even (q i) := by
        intro i hi; rw [Nat.even_iff, hpa i hi, hAC.1]
      have heC : ∀ i ∈ C, Even (q i) := by
        intro i hi; rw [Nat.even_iff, hpc i hi, hAC.2]
      exact ⟨A, C, finish A C B ha hc hb hac hzeroA hzeroC heA heC
        (fun i j ↦ by rw [hlen i j]; omega) (fun S hS ↦ (hterm S hS).2.1)
        (fun h ↦ (hm3 h).elim)⟩
    · have heB : ∀ i ∈ B, Even (q i) := by
        intro i hi; rw [Nat.even_iff, hpb i hi, hBC.1]
      have heC : ∀ i ∈ C, Even (q i) := by
        intro i hi; rw [Nat.even_iff, hpc i hi, hBC.2]
      exact ⟨B, C, finish B C A hb hc ha hbc hzeroB hzeroC heB heC
        (fun i j ↦ by rw [hlen i j]; omega) (fun S hS ↦ (hterm S hS).1)
        (fun h ↦ (hm3 h).elim)⟩

#print axioms even_terminals

end

end HalfCuts
