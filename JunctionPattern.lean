import RailJunction

/-!
# Perfect matching patterns on the rail junction

Each perfect matching on the rail junction has one of the eight patterns.
Each vertex has four incident edges.
Thus, `Perfect` gives 24 row equations.
On each long path, adjacent segments have opposite values.
Each triangle sets its internal edges from two external ports.
-/

namespace RailJunction

open Finset RailBridge

private def triRow (a b : Fin 12) (s : Seg) : Fin 4 → E :=
  ![Sum.inl a, Sum.inl b, Sum.inr (s, false), Sum.inr (s, true)]

private def pathRow (s₁ s₂ : Seg) : Fin 4 → E :=
  ![Sum.inr (s₁, false), Sum.inr (s₁, true), Sum.inr (s₂, false), Sum.inr (s₂, true)]

/-- The four incident edges of each vertex. -/
private def inc : V → Fin 4 → E :=
  ![triRow 1 2 (Sum.inl 0),
    triRow 0 2 (Sum.inr (0, 0)),
    triRow 0 1 (Sum.inr (1, 0)),
    triRow 4 5 (Sum.inl 1),
    triRow 3 5 (Sum.inr (0, 6)),
    triRow 3 4 (Sum.inr (1, 6)),
    triRow 7 8 (Sum.inl 1),
    triRow 6 8 (Sum.inl 2),
    triRow 6 7 (Sum.inl 3),
    triRow 10 11 (Sum.inl 0),
    triRow 9 11 (Sum.inl 2),
    triRow 9 10 (Sum.inl 3),
    pathRow (Sum.inr (0, 0)) (Sum.inr (0, 1)),
    pathRow (Sum.inr (0, 1)) (Sum.inr (0, 2)),
    pathRow (Sum.inr (0, 2)) (Sum.inr (0, 3)),
    pathRow (Sum.inr (0, 3)) (Sum.inr (0, 4)),
    pathRow (Sum.inr (0, 4)) (Sum.inr (0, 5)),
    pathRow (Sum.inr (0, 5)) (Sum.inr (0, 6)),
    pathRow (Sum.inr (1, 0)) (Sum.inr (1, 1)),
    pathRow (Sum.inr (1, 1)) (Sum.inr (1, 2)),
    pathRow (Sum.inr (1, 2)) (Sum.inr (1, 3)),
    pathRow (Sum.inr (1, 3)) (Sum.inr (1, 4)),
    pathRow (Sum.inr (1, 4)) (Sum.inr (1, 5)),
    pathRow (Sum.inr (1, 5)) (Sum.inr (1, 6))]

private lemma inc_inj : ∀ v : V, ∀ i j : Fin 4, inc v i = inc v j → i = j := by
  decide

private lemma inc_iff :
    ∀ v : V, ∀ e : E, ((ends e).1 = v ∨ (ends e).2 = v) ↔ ∃ i : Fin 4, inc v i = e := by
  decide

private def triCount (A : Finset E) (i : Fin 12) : ℕ :=
  if Sum.inl i ∈ A then 1 else 0

private lemma row_sum {A : Finset E} (hA : Perfect A) (v : V) :
    ((if inc v 0 ∈ A then 1 else 0) + (if inc v 1 ∈ A then 1 else 0)) +
    ((if inc v 2 ∈ A then 1 else 0) + (if inc v 3 ∈ A then 1 else 0)) = 1 := by
  obtain ⟨e, ⟨heA, hev⟩, huniq⟩ := hA v
  obtain ⟨i₀, hi₀⟩ := (inc_iff v e).mp hev
  have hmem : ∀ i : Fin 4, inc v i ∈ A ↔ i = i₀ := by
    intro i
    constructor
    · intro hi
      have heq : inc v i = e := huniq (inc v i) ⟨hi, (inc_iff v (inc v i)).mpr ⟨i, rfl⟩⟩
      exact inc_inj v i i₀ (heq.trans hi₀.symm)
    · rintro rfl
      simpa [hi₀] using heA
  fin_cases i₀ <;> simp [hmem]

private lemma eq_decide_toNat {n : ℕ} (hn : n ≤ 1) : n = (decide (n = 1)).toNat := by
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl

private lemma mem_iff_of_triCount {A : Finset E} {i : Fin 12} {b : Bool}
    (h : triCount A i = b.toNat) : Sum.inl i ∈ A ↔ b = true := by
  by_cases hm : Sum.inl i ∈ A <;> cases b <;> simp [triCount, hm] at h ⊢

private lemma tri_of_fst_snd {t0 t1 t2 x0 x1 x2 : ℕ}
    (h0 : t1 + t2 + x0 = 1) (h1 : t0 + t2 + x1 = 1) (h2 : t0 + t1 + x2 = 1)
    {r a : Bool} (hr : x0 = r.toNat) (ha : x1 = a.toNat) :
    x2 = (r == a).toNat ∧
    t0 = (r && !a).toNat ∧ t1 = (!r && a).toNat ∧ t2 = (!r && !a).toNat := by
  cases r <;> cases a <;> simp at hr ha ⊢ <;> omega

private lemma tri_of_snd_thd {t0 t1 t2 x0 x1 x2 : ℕ}
    (h0 : t1 + t2 + x0 = 1) (h1 : t0 + t2 + x1 = 1) (h2 : t0 + t1 + x2 = 1)
    {r a : Bool} (ha : x1 = a.toNat) (hb : x2 = (r == a).toNat) :
    x0 = r.toNat ∧
    t0 = (r && !a).toNat ∧ t1 = (!r && a).toNat ∧ t2 = (!r && !a).toNat := by
  cases r <;> cases a <;> simp at ha hb ⊢ <;> omega

private lemma path_alt (c : Fin 7 → ℕ)
    (h0 : c 0 + c 1 = 1) (h1 : c 1 + c 2 = 1) (h2 : c 2 + c 3 = 1)
    (h3 : c 3 + c 4 = 1) (h4 : c 4 + c 5 = 1) (h5 : c 5 + c 6 = 1)
    {b : Bool} (hb : c 0 = b.toNat) :
    ∀ j : Fin 7, c j = (if j.val % 2 = 0 then b else !b).toNat := by
  intro j
  fin_cases j <;> cases b <;> simp at hb ⊢ <;> omega

/-- Each perfect matching on the rail junction obeys `Fits` for one of the eight patterns. -/
theorem perfect_pattern {A : Finset E} (hA : Perfect A) : ∃ x, Fits A x := by
  have r0 : triCount A 1 + triCount A 2 + countSeg A (Sum.inl 0) = 1 := row_sum hA 0
  have r1 : triCount A 0 + triCount A 2 + countSeg A (Sum.inr (0, 0)) = 1 := row_sum hA 1
  have r2 : triCount A 0 + triCount A 1 + countSeg A (Sum.inr (1, 0)) = 1 := row_sum hA 2
  have r3 : triCount A 4 + triCount A 5 + countSeg A (Sum.inl 1) = 1 := row_sum hA 3
  have r4 : triCount A 3 + triCount A 5 + countSeg A (Sum.inr (0, 6)) = 1 := row_sum hA 4
  have r5 : triCount A 3 + triCount A 4 + countSeg A (Sum.inr (1, 6)) = 1 := row_sum hA 5
  have r6 : triCount A 7 + triCount A 8 + countSeg A (Sum.inl 1) = 1 := row_sum hA 6
  have r7 : triCount A 6 + triCount A 8 + countSeg A (Sum.inl 2) = 1 := row_sum hA 7
  have r8 : triCount A 6 + triCount A 7 + countSeg A (Sum.inl 3) = 1 := row_sum hA 8
  have r9 : triCount A 10 + triCount A 11 + countSeg A (Sum.inl 0) = 1 := row_sum hA 9
  have r10 : triCount A 9 + triCount A 11 + countSeg A (Sum.inl 2) = 1 := row_sum hA 10
  have r11 : triCount A 9 + triCount A 10 + countSeg A (Sum.inl 3) = 1 := row_sum hA 11
  have r12 : countSeg A (Sum.inr (0, 0)) + countSeg A (Sum.inr (0, 1)) = 1 := row_sum hA 12
  have r13 : countSeg A (Sum.inr (0, 1)) + countSeg A (Sum.inr (0, 2)) = 1 := row_sum hA 13
  have r14 : countSeg A (Sum.inr (0, 2)) + countSeg A (Sum.inr (0, 3)) = 1 := row_sum hA 14
  have r15 : countSeg A (Sum.inr (0, 3)) + countSeg A (Sum.inr (0, 4)) = 1 := row_sum hA 15
  have r16 : countSeg A (Sum.inr (0, 4)) + countSeg A (Sum.inr (0, 5)) = 1 := row_sum hA 16
  have r17 : countSeg A (Sum.inr (0, 5)) + countSeg A (Sum.inr (0, 6)) = 1 := row_sum hA 17
  have r18 : countSeg A (Sum.inr (1, 0)) + countSeg A (Sum.inr (1, 1)) = 1 := row_sum hA 18
  have r19 : countSeg A (Sum.inr (1, 1)) + countSeg A (Sum.inr (1, 2)) = 1 := row_sum hA 19
  have r20 : countSeg A (Sum.inr (1, 2)) + countSeg A (Sum.inr (1, 3)) = 1 := row_sum hA 20
  have r21 : countSeg A (Sum.inr (1, 3)) + countSeg A (Sum.inr (1, 4)) = 1 := row_sum hA 21
  have r22 : countSeg A (Sum.inr (1, 4)) + countSeg A (Sum.inr (1, 5)) = 1 := row_sum hA 22
  have r23 : countSeg A (Sum.inr (1, 5)) + countSeg A (Sum.inr (1, 6)) = 1 := row_sum hA 23
  let r : Bool := decide (countSeg A (Sum.inl 0) = 1)
  let a : Bool := decide (countSeg A (Sum.inr (0, 0)) = 1)
  let c : Bool := decide (countSeg A (Sum.inl 2) = 1)
  have hr : countSeg A (Sum.inl 0) = r.toNat := eq_decide_toNat (by omega)
  have ha : countSeg A (Sum.inr (0, 0)) = a.toNat := eq_decide_toNat (by omega)
  have hc : countSeg A (Sum.inl 2) = c.toNat := eq_decide_toNat (by omega)
  obtain ⟨hb, ht0, ht1, ht2⟩ := tri_of_fst_snd r0 r1 r2 hr ha
  have hl0 := path_alt (fun j => countSeg A (Sum.inr (0, j))) r12 r13 r14 r15 r16 r17 ha
  have hl1 := path_alt (fun j => countSeg A (Sum.inr (1, j))) r18 r19 r20 r21 r22 r23 hb
  have hl06 : countSeg A (Sum.inr (0, 6)) = a.toNat := by simpa using hl0 6
  have hl16 : countSeg A (Sum.inr (1, 6)) = (r == a).toNat := by simpa using hl1 6
  obtain ⟨hs1, ht3, ht4, ht5⟩ := tri_of_snd_thd r3 r4 r5 hl06 hl16
  obtain ⟨_, ht6, ht7, ht8⟩ := tri_of_fst_snd r6 r7 r8 hs1 hc
  obtain ⟨_, ht9, ht10, ht11⟩ := tri_of_fst_snd r9 r10 r11 hr hc
  refine ⟨(r, a, c), ?_, hr, ?_⟩
  · intro i
    fin_cases i
    · exact mem_iff_of_triCount ht0
    · exact mem_iff_of_triCount ht1
    · exact mem_iff_of_triCount ht2
    · exact mem_iff_of_triCount ht3
    · exact mem_iff_of_triCount ht4
    · exact mem_iff_of_triCount ht5
    · exact mem_iff_of_triCount ht6
    · exact mem_iff_of_triCount ht7
    · exact mem_iff_of_triCount ht8
    · exact mem_iff_of_triCount ht9
    · exact mem_iff_of_triCount ht10
    · exact mem_iff_of_triCount ht11
  · intro i j
    fin_cases i
    · exact hl0 j
    · exact hl1 j

#print axioms perfect_pattern

end RailJunction
