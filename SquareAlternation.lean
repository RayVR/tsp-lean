import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# A cycle through four pairs of positions

Each row has one of eleven masks. Sort the masks and check
the possible cycles in the complement.
-/

namespace FractionalCuts

private def allFin (p : Fin 4 → Bool) : Bool :=
  (List.finRange 4).all p

private def permCodes : List (Fin 256) :=
  [228, 180, 216, 120, 156, 108, 225, 177, 201, 57, 141, 45,
    210, 114, 198, 54, 78, 30, 147, 99, 135, 39, 75, 27]

private def pairCodes : List (Fin 256) :=
  [228, 216, 156, 201, 141, 78]

private def tripleCodes : List (Fin 256) :=
  [228, 180, 120, 57]

private def decode (code : Fin 256) (i : Fin 4) : Fin 4 :=
  ⟨code.val / 4 ^ i.val % 4, Nat.mod_lt _ (by omega)⟩

private def hasAlternation (R : Fin 4 → Fin 4 → Bool) : Bool :=
  permCodes.any fun f => permCodes.any fun g => allFin fun i =>
    !R (decode f i) (decode g i) && !R (decode f (i + 1)) (decode g i)

private def sixFree (R : Fin 4 → Fin 4 → Bool) : Bool :=
  tripleCodes.all fun f => permCodes.all fun g =>
    decide (R (decode f 0) (decode g 1) = true →
      R (decode f 0) (decode g 2) = true →
      R (decode f 1) (decode g 0) = true →
      R (decode f 1) (decode g 2) = true →
      R (decode f 2) (decode g 0) = true →
      R (decode f 2) (decode g 1) = true → False)

private def admissibleFast (R : Fin 4 → Fin 4 → Bool) : Bool :=
  (allFin fun j => tripleCodes.all fun f =>
    decide (R (decode f 0) j = true → R (decode f 1) j = true →
      R (decode f 2) j = true → False)) &&
  (pairCodes.all fun f => pairCodes.all fun g =>
    decide (R (decode f 0) (decode g 0) = true →
      R (decode f 0) (decode g 1) = true →
      R (decode f 1) (decode g 0) = true →
      R (decode f 1) (decode g 1) = true → False)) &&
  sixFree R

private theorem permCode_injective {f : Fin 256} (hf : f ∈ permCodes) :
    Function.Injective (decode f) := by
  simp only [permCodes, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

private theorem pairCode_mem {f : Fin 256} (hf : f ∈ pairCodes) :
    f ∈ permCodes := by
  simp only [pairCodes, permCodes, List.mem_cons, List.not_mem_nil,
    or_false] at hf ⊢
  tauto

private theorem tripleCode_mem {f : Fin 256} (hf : f ∈ tripleCodes) :
    f ∈ permCodes := by
  simp only [tripleCodes, permCodes, List.mem_cons, List.not_mem_nil,
    or_false] at hf ⊢
  tauto

private def rowMask : Fin 11 → Fin 4 → Bool :=
  ![![false, false, false, false],
    ![true, false, false, false], ![false, true, false, false],
    ![false, false, true, false], ![false, false, false, true],
    ![true, true, false, false], ![true, false, true, false],
    ![true, false, false, true], ![false, true, true, false],
    ![false, true, false, true], ![false, false, true, true]]

private def rows (r0 r1 r2 r3 : Fin 11) : Fin 4 → Fin 4 → Bool :=
  ![rowMask r0, rowMask r1, rowMask r2, rowMask r3]

private def codes (r0 r1 r2 r3 : Fin 11) : Fin 4 → Fin 11 :=
  ![r0, r1, r2, r3]

private theorem rows_codes (r0 r1 r2 r3 : Fin 11) (i j : Fin 4) :
    rows r0 r1 r2 r3 i j = rowMask (codes r0 r1 r2 r3 i) j := by
  fin_cases i <;> rfl

private theorem codes_reindex (C : Fin 4 → Fin 11) (p : Equiv.Perm (Fin 4))
    (i : Fin 4) :
    codes (C (p 0)) (C (p 1)) (C (p 2)) (C (p 3)) i = C (p i) := by
  fin_cases i <;> rfl

private theorem sortPerm_order (C : Fin 4 → Fin 11) :
    (C (Tuple.sort C 0)).val ≤ (C (Tuple.sort C 1)).val ∧
    (C (Tuple.sort C 1)).val ≤ (C (Tuple.sort C 2)).val ∧
    (C (Tuple.sort C 2)).val ≤ (C (Tuple.sort C 3)).val := by
  have h := Tuple.monotone_sort C
  exact ⟨h (by decide), h (by decide), h (by decide)⟩

private theorem row_encoded_cells :
    ∀ r0 r1 r2 r3 : Bool,
      (∀ a b c : Fin 4,
        ![r0, r1, r2, r3] a = true →
        ![r0, r1, r2, r3] b = true →
        ![r0, r1, r2, r3] c = true → a = b ∨ a = c ∨ b = c) →
      ∃ code, rowMask code = ![r0, r1, r2, r3] := by
  decide

private theorem row_encoded (r : Fin 4 → Bool)
    (hr : ∀ a b c, r a = true → r b = true → r c = true →
      a = b ∨ a = c ∨ b = c) :
    ∃ code, rowMask code = r := by
  have hrow : ![r 0, r 1, r 2, r 3] = r := by
    funext i
    fin_cases i <;> rfl
  have h := row_encoded_cells (r 0) (r 1) (r 2) (r 3)
  rw [hrow] at h
  exact h hr

set_option maxHeartbeats 5000000 in
private theorem sorted_check :
    ∀ r0 r1 r2 r3 : Fin 11,
      r0.val ≤ r1.val → r1.val ≤ r2.val → r2.val ≤ r3.val →
      admissibleFast (rows r0 r1 r2 r3) = true →
      hasAlternation (rows r0 r1 r2 r3) = true := by
  decide

private theorem admissibleFast_iff (R : Fin 4 → Fin 4 → Bool) :
    admissibleFast R = true ↔
      (∀ j, ∀ f ∈ tripleCodes,
        R (decode f 0) j = true → R (decode f 1) j = true →
        R (decode f 2) j = true → False) ∧
      (∀ f ∈ pairCodes, ∀ g ∈ pairCodes,
        R (decode f 0) (decode g 0) = true →
        R (decode f 0) (decode g 1) = true →
        R (decode f 1) (decode g 0) = true →
        R (decode f 1) (decode g 1) = true → False) ∧
      (∀ f ∈ tripleCodes, ∀ g ∈ permCodes,
        R (decode f 0) (decode g 1) = true →
        R (decode f 0) (decode g 2) = true →
        R (decode f 1) (decode g 0) = true →
        R (decode f 1) (decode g 2) = true →
        R (decode f 2) (decode g 0) = true →
        R (decode f 2) (decode g 1) = true → False) := by
  simp only [admissibleFast, sixFree, allFin, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq, Bool.and_eq_true]
  tauto

private theorem hasAlternation_iff (R : Fin 4 → Fin 4 → Bool) :
    hasAlternation R = true ↔
      ∃ f ∈ permCodes, ∃ g ∈ permCodes, ∀ i,
          R (decode f i) (decode g i) = false ∧
          R (decode f (i + 1)) (decode g i) = false := by
  simp only [hasAlternation, allFin, List.any_eq_true,
    List.all_eq_true, List.mem_finRange, Bool.and_eq_true, Bool.not_eq_true,
    decide_eq_true_eq, true_implies]
  constructor
  · rintro ⟨f, hf, g, hg, hfg⟩
    refine ⟨f, hf, g, hg, ?_⟩
    intro i
    simpa using hfg i
  · rintro ⟨f, hf, g, hg, hfg⟩
    refine ⟨f, hf, g, hg, ?_⟩
    intro i
    simpa using hfg i

private theorem transport_admissible (R : Fin 4 → Fin 4 → Prop)
    (B S : Fin 4 → Fin 4 → Bool) (p : Equiv.Perm (Fin 4))
    (hB : ∀ i j, B i j = true ↔ R i j)
    (hs : ∀ i j, S i j = B (p i) j)
    (hc : ∀ j a b c, R a j → R b j → R c j →
      a = b ∨ a = c ∨ b = c)
    (h4 : ∀ a b c d, R a c → R a d → R b c → R b d →
      a = b ∨ c = d)
    (h6 : ∀ a b c i j k, R a j → R a k → R b i → R b k →
      R c i → R c j →
      a = b ∨ a = c ∨ b = c ∨ i = j ∨ i = k ∨ j = k) :
    admissibleFast S = true := by
  apply (admissibleFast_iff S).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro j f hf h0 h1 h2
    have hf' := permCode_injective (tripleCode_mem hf)
    have ht := hc j (p (decode f 0)) (p (decode f 1)) (p (decode f 2))
      ((hB _ _).mp (hs _ _ ▸ h0)) ((hB _ _).mp (hs _ _ ▸ h1))
      ((hB _ _).mp (hs _ _ ▸ h2))
    rcases ht with h01 | h02 | h12
    · exact (by decide : (0 : Fin 4) ≠ 1) (hf' (p.injective h01))
    · exact (by decide : (0 : Fin 4) ≠ 2) (hf' (p.injective h02))
    · exact (by decide : (1 : Fin 4) ≠ 2) (hf' (p.injective h12))
  · intro f hf g hg h00 h01 h10 h11
    have hf' := permCode_injective (pairCode_mem hf)
    have hg' := permCode_injective (pairCode_mem hg)
    have ht := h4 (p (decode f 0)) (p (decode f 1)) (decode g 0) (decode g 1)
      ((hB _ _).mp (hs _ _ ▸ h00)) ((hB _ _).mp (hs _ _ ▸ h01))
      ((hB _ _).mp (hs _ _ ▸ h10)) ((hB _ _).mp (hs _ _ ▸ h11))
    rcases ht with hrow | hcol
    · exact (by decide : (0 : Fin 4) ≠ 1) (hf' (p.injective hrow))
    · exact (by decide : (0 : Fin 4) ≠ 1) (hg' hcol)
  · intro f hf g hg h01 h02 h10 h12 h20 h21
    have hf' := permCode_injective (tripleCode_mem hf)
    have hg' := permCode_injective hg
    have ht := h6 (p (decode f 0)) (p (decode f 1)) (p (decode f 2))
      (decode g 0) (decode g 1) (decode g 2)
      ((hB _ _).mp (hs _ _ ▸ h01)) ((hB _ _).mp (hs _ _ ▸ h02))
      ((hB _ _).mp (hs _ _ ▸ h10)) ((hB _ _).mp (hs _ _ ▸ h12))
      ((hB _ _).mp (hs _ _ ▸ h20)) ((hB _ _).mp (hs _ _ ▸ h21))
    rcases ht with hab | hac | hbc | hij | hik | hjk
    · exact (by decide : (0 : Fin 4) ≠ 1) (hf' (p.injective hab))
    · exact (by decide : (0 : Fin 4) ≠ 2) (hf' (p.injective hac))
    · exact (by decide : (1 : Fin 4) ≠ 2) (hf' (p.injective hbc))
    · exact (by decide : (0 : Fin 4) ≠ 1) (hg' hij)
    · exact (by decide : (0 : Fin 4) ≠ 2) (hg' hik)
    · exact (by decide : (1 : Fin 4) ≠ 2) (hg' hjk)

private theorem reconstruct_cycle (R : Fin 4 → Fin 4 → Prop)
    (B S : Fin 4 → Fin 4 → Bool) (p : Equiv.Perm (Fin 4))
    (hB : ∀ i j, B i j = false ↔ ¬ R i j)
    (hs : ∀ i j, S i j = B (p i) j)
    (hS : hasAlternation S = true) :
    ∃ f g : Equiv.Perm (Fin 4), ∀ i,
      ¬ R (f i) (g i) ∧ ¬ R (f (i + 1)) (g i) := by
  obtain ⟨f, hfmem, g, hgmem, hfg⟩ := (hasAlternation_iff S).mp hS
  have hf := permCode_injective hfmem
  have hg := permCode_injective hgmem
  let F0 : Equiv.Perm (Fin 4) := Equiv.ofBijective (decode f)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf, rfl⟩)
  let F : Equiv.Perm (Fin 4) := F0.trans p
  let G : Equiv.Perm (Fin 4) := Equiv.ofBijective (decode g)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg, rfl⟩)
  refine ⟨F, G, ?_⟩
  intro i
  have hi := hfg i
  rw [hs, hs] at hi
  simpa only [F, F0, G, Equiv.trans_apply, Equiv.ofBijective_apply, hB] using hi

/-- The row and column bounds and the two pattern restrictions give a cycle in the complement. -/
theorem square_alternation (R : Fin 4 → Fin 4 → Prop)
    (hr : ∀ i a b c, R i a → R i b → R i c →
      a = b ∨ a = c ∨ b = c)
    (hc : ∀ j a b c, R a j → R b j → R c j →
      a = b ∨ a = c ∨ b = c)
    (h4 : ∀ a b c d, R a c → R a d → R b c → R b d →
      a = b ∨ c = d)
    (h6 : ∀ a b c i j k, R a j → R a k → R b i → R b k →
      R c i → R c j →
      a = b ∨ a = c ∨ b = c ∨ i = j ∨ i = k ∨ j = k) :
    ∃ f g : Equiv.Perm (Fin 4), ∀ i,
      ¬ R (f i) (g i) ∧ ¬ R (f (i + 1)) (g i) := by
  classical
  let B : Fin 4 → Fin 4 → Bool := fun i j => decide (R i j)
  have hrB (i) : ∀ a b c, B i a = true → B i b = true → B i c = true →
      a = b ∨ a = c ∨ b = c := by
    simpa only [B, decide_eq_true_eq] using hr i
  obtain ⟨r0, h0⟩ := row_encoded (B 0) (hrB 0)
  obtain ⟨r1, h1⟩ := row_encoded (B 1) (hrB 1)
  obtain ⟨r2, h2⟩ := row_encoded (B 2) (hrB 2)
  obtain ⟨r3, h3⟩ := row_encoded (B 3) (hrB 3)
  have hrows : rows r0 r1 r2 r3 = B := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  let C := codes r0 r1 r2 r3
  let p := Tuple.sort C
  obtain ⟨hp01, hp12, hp23⟩ := sortPerm_order C
  let s0 := C (p 0)
  let s1 := C (p 1)
  let s2 := C (p 2)
  let s3 := C (p 3)
  have hs (i j : Fin 4) : rows s0 s1 s2 s3 i j = B (p i) j := by
    calc
      rows s0 s1 s2 s3 i j = rowMask (codes s0 s1 s2 s3 i) j :=
        rows_codes s0 s1 s2 s3 i j
      _ = rowMask (C (p i)) j := by rw [codes_reindex C p i]
      _ = rows r0 r1 r2 r3 (p i) j :=
        (rows_codes r0 r1 r2 r3 (p i) j).symm
      _ = B (p i) j := by rw [hrows]
  change s0.val ≤ s1.val at hp01
  change s1.val ≤ s2.val at hp12
  change s2.val ≤ s3.val at hp23
  have hBtrue : ∀ i j, B i j = true ↔ R i j := by
    simp [B]
  have hadm : admissibleFast (rows s0 s1 s2 s3) = true :=
    transport_admissible R B (rows s0 s1 s2 s3) p hBtrue hs hc h4 h6
  have hS : hasAlternation (rows s0 s1 s2 s3) = true :=
    sorted_check s0 s1 s2 s3 hp01 hp12 hp23 hadm
  apply reconstruct_cycle R B (rows s0 s1 s2 s3) p
  · simp [B]
  · exact hs
  · exact hS

#print axioms square_alternation

end FractionalCuts
