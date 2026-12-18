import ZigzagConnector
import TourArcs

/-!
# Tours from one rail and two exterior paths

Four tours use the two orientations of each zigzag connector.
Their mean cost gives the rail bound.
-/

namespace RailMixture

open Finset TSPRealTours SelectedCutTours

noncomputable section

variable {V : Type}

private def cycleCost (c : V → V → ℝ) : List V → ℝ
  | [] => 0
  | a :: L => pathCost c a L a

private theorem pathCost_append_cons (c : V → V → ℝ) (a b z : V)
    (L R : List V) :
    pathCost c a (L ++ b :: R) z = pathCost c a L b + pathCost c b R z := by
  induction L generalizing a with
  | nil => simp [pathCost]
  | cons d L ih => simp only [List.cons_append, pathCost, ih, add_assoc]

private theorem pathCost_tail_append (c : V → V → ℝ) (r z : V)
    (L R : List V) (hL : L ≠ []) :
    pathCost c (L.headD r) (L.tail ++ R) z =
      line c L + pathCost c (L.getLast?.getD r) R z := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons a L ih =>
      cases L with
      | nil => simp [line, pathCost]
      | cons b L =>
          simp only [List.headD_cons, List.tail_cons, line, pathCost]
          have h := ih (by simp : b :: L ≠ [])
          simp only [List.headD_cons, List.tail_cons] at h
          rw [show b :: L ++ R = b :: (L ++ R) by simp]
          rw [pathCost]
          rw [h]
          simp only [List.getLast?_cons_cons]
          ring

private theorem cycleCost_blocks (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a) (r : V)
    (J A K B : List V) (hJ : J ≠ []) (hK : K ≠ []) :
    cycleCost c (J ++ A ++ K.reverse ++ B) =
      line c J + pathCost c (J.getLast?.getD r) A (K.getLast?.getD r) +
      line c K + pathCost c (K.headD r) B (J.headD r) := by
  have hKr : K.reverse ≠ [] := by
    intro hr
    exact hK (List.reverse_eq_nil_iff.mp hr)
  cases J with
  | nil => exact (hJ rfl).elim
  | cons j J =>
      simp only [List.cons_append, cycleCost]
      have hfirst := pathCost_tail_append c r j (j :: J)
        (A ++ K.reverse ++ B) (by simp)
      simp only [List.headD_cons, List.tail_cons] at hfirst
      rw [show J ++ A ++ K.reverse ++ B = J ++ (A ++ K.reverse ++ B) by
        simp [List.append_assoc]]
      rw [hfirst]
      have hsplit : K.reverse ++ B =
          (K.reverse).headD r :: ((K.reverse).tail ++ B) := by
        cases h : K.reverse with
        | nil => exact (hKr h).elim
        | cons k R => simp [h]
      rw [show A ++ K.reverse ++ B = A ++ (K.reverse ++ B) by simp [List.append_assoc],
        hsplit, pathCost_append_cons]
      rw [pathCost_tail_append c r j K.reverse B hKr, line_reverse c hc]
      have hhead : K.reverse.headD r = K.getLast?.getD r := by
        rw [← List.dropLast_append_getLast hK]
        simp [List.headD]
      have hlast : K.reverse.getLast?.getD r = K.headD r := by
        cases K <;> simp [List.headD]
      rw [hhead, hlast]
      simp only [List.headD_cons]
      ring

private theorem lower_cycle [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (r : V) (m : ℝ)
    (hmin : ∀ l, IsTour r l → m ≤ pathCost c r l r)
    (base L : List V) (hbase : base.Nodup) (hcover : ∀ v : V, v ∈ base)
    (hperm : L.Perm base) (hne : L ≠ []) :
    m ≤ cycleCost c L := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons a L =>
      have ht : IsTour a L := by
        refine ⟨(List.nodup_cons.mp (hperm.nodup_iff.mpr hbase)).2,
          (List.nodup_cons.mp (hperm.nodup_iff.mpr hbase)).1, ?_⟩
        intro v
        have hv : v ∈ a :: L := hperm.mem_iff.mpr (hcover v)
        simpa using hv
      rcases ht.2.2 r with hroot | hroot
      · subst a
        exact hmin L ht
      · obtain ⟨p, q, rfl⟩ := List.append_of_mem hroot
        have hrot := hmin (q ++ a :: p) (rotate_isTour a r p q ht)
        rw [← rotate_cost c a r p q] at hrot
        exact hrot

/-- Four independently oriented connectors give a lower bound for a split of
the first rail. -/
theorem rail_tour [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (r : V) (m : ℝ)
    (hmin : ∀ l, IsTour r l → m ≤ pathCost c r l r)
    (I J K : List V) (hJne : J ≠ []) (hKne : K ≠ [])
    (hn : (I ++ J ++ K).Nodup) (hcover : ∀ v : V, v ∈ I ++ J ++ K)
    (q : ℕ) (hq : q ≤ I.length) :
    m ≤ line c J + line c K +
      link c (J.headD r) (K.headD r) (I.take q) +
      link c (J.getLast?.getD r) (K.getLast?.getD r) (I.drop q).reverse := by
  let P := I.take q
  let Q := I.drop q
  let A₀ := zig Q.reverse
  let A₁ := (zig Q.reverse).reverse
  let B₀ := zig P
  let B₁ := (zig P).reverse
  have hA₀ : A₀.Perm Q := (zig_perm Q.reverse).trans (List.reverse_perm Q)
  have hA₁ : A₁.Perm Q := (List.reverse_perm (zig Q.reverse)).trans hA₀
  have hB₀ : B₀.Perm P := zig_perm P
  have hB₁ : B₁.Perm P := (List.reverse_perm (zig P)).trans hB₀
  have full_perm (A B : List V) (hA : A.Perm Q) (hB : B.Perm P) :
      (J ++ A ++ K.reverse ++ B).Perm (I ++ J ++ K) := by
    have h₁ : (J ++ A ++ K.reverse ++ B).Perm (J ++ Q ++ K ++ P) :=
      (((List.Perm.refl J).append hA).append (List.reverse_perm K)).append hB
    have h₂ : (J ++ Q ++ K ++ P).Perm (P ++ J ++ Q ++ K) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm : ((J ++ Q ++ K) ++ P).Perm (P ++ (J ++ Q ++ K)))
    have h₃ : (P ++ J ++ Q ++ K).Perm (P ++ Q ++ J ++ K) := by
      simpa only [List.append_assoc] using (List.Perm.append_left P
        ((List.perm_append_comm : (J ++ Q).Perm (Q ++ J)).append_right K))
    have hPQ : P ++ Q = I := by
      by_cases h : q ≤ I.length
      · simp [P, Q]
      · exact (h hq).elim
    simpa only [hPQ, List.append_assoc] using h₁.trans (h₂.trans h₃)
  have lower (A B : List V) (hA : A.Perm Q) (hB : B.Perm P) :
      m ≤ cycleCost c (J ++ A ++ K.reverse ++ B) :=
    lower_cycle c r m hmin (I ++ J ++ K) _ hn hcover (full_perm A B hA hB) (by
      intro he
      simp [hJne] at he)
  have h₀₀ := lower A₀ B₀ hA₀ hB₀
  have h₀₁ := lower A₀ B₁ hA₀ hB₁
  have h₁₀ := lower A₁ B₀ hA₁ hB₀
  have h₁₁ := lower A₁ B₁ hA₁ hB₁
  rw [cycleCost_blocks c hc r J A₀ K B₀ hJne hKne] at h₀₀
  rw [cycleCost_blocks c hc r J A₀ K B₁ hJne hKne] at h₀₁
  rw [cycleCost_blocks c hc r J A₁ K B₀ hJne hKne] at h₁₀
  rw [cycleCost_blocks c hc r J A₁ K B₁ hJne hKne] at h₁₁
  have hP₀ : pathCost c (K.headD r) B₀ (J.headD r) =
      pathCost c (J.headD r) (zig P).reverse (K.headD r) := by
    simpa [B₀] using pathCost_reverse c hc (K.headD r) (zig P) (J.headD r)
  have hP₁ : pathCost c (K.headD r) B₁ (J.headD r) =
      pathCost c (J.headD r) (zig P) (K.headD r) := by
    simpa [B₁] using pathCost_reverse c hc (K.headD r) (zig P).reverse (J.headD r)
  rw [hP₀] at h₀₀ h₁₀
  rw [hP₁] at h₀₁ h₁₁
  simp only [A₀, A₁, Q, P, B₀, B₁] at h₀₀ h₀₁ h₁₀ h₁₁
  simp only [link]
  linarith

/-- Use a different exterior for an empty prefix or suffix.
The charges `A` and `B` include the change in path cost.
Each exterior path can have one city. -/
theorem splice_bound [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (r : V) (m : ℝ) (hmin : ∀ l, IsTour r l → m ≤ pathCost c r l r)
    (I J K : List V) (hI : 2 ≤ I.length) (hJ : J ≠ []) (hK : K ≠ [])
    (hn : (I ++ J ++ K).Nodup) (hcover : ∀ v : V, v ∈ I ++ J ++ K)
    (A B : ℝ)
    (h₀ : m ≤ line c J + line c K + A +
      link c (J.getLast?.getD r) (K.getLast?.getD r) I.reverse)
    (h₁ : m ≤ line c J + line c K + link c (J.headD r) (K.headD r) I + B) :
    ((I.length + 1 : ℕ) : ℝ) * m ≤
      ((I.length + 1 : ℕ) : ℝ) * (line c J + line c K) +
        (A + B +
          (1 + ((I.length - 1 : ℕ) : ℝ) / 2) *
            (c (J.headD r) (I.headD r) + c (I.headD r) (K.headD r) +
              c (J.getLast?.getD r) (I.getLast?.getD r) +
              c (I.getLast?.getD r) (K.getLast?.getD r)) +
          ((I.length - 1 : ℕ) : ℝ) / 2 *
            (c (J.headD r) ((I.drop 1).headD r) + c ((I.drop 1).headD r) (K.headD r) +
              c (J.getLast?.getD r) ((I.reverse.drop 1).headD r) +
              c ((I.reverse.drop 1).headD r) (K.getLast?.getD r)) +
          2 * line c I + ((I.length - 1 : ℕ) : ℝ) * skip c I) := by
  let y := J.headD r
  let z := K.headD r
  let w := J.getLast?.getD r
  let t := K.getLast?.getD r
  have hq (q : ℕ) (hq : q ∈ range (I.length + 1)) :
      m ≤ (line c J + line c K) +
        (link c y z (I.take q) + link c w t (I.drop q).reverse) +
        (if q = 0 then A - c y z else 0) +
        (if q = I.length then B - c w t else 0) := by
    by_cases h : q = 0
    · subst q
      simp only [List.take_zero, List.drop_zero, link_nil, if_true,
        if_neg (show 0 ≠ I.length by omega), w, t]
      linarith
    by_cases k : q = I.length
    · subst q
      simp only [List.take_length, List.drop_length, List.reverse_nil, link_nil, if_true,
        if_neg h, y, z]
      linarith
    rw [if_neg h, if_neg k, add_zero, add_zero, ← add_assoc]
    exact rail_tour c hc r m hmin I J K hJ hK hn hcover q (Nat.le_of_lt_succ (mem_range.mp hq))
  have hs := sum_le_sum hq
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
    connector_sum_default c hc r y z w t I hI] at hs
  simp only [sum_const, card_range, nsmul_eq_mul, sum_ite_eq', mem_range,
    Nat.lt_succ_self, Nat.zero_lt_succ, if_true, y, z, w, t] at hs
  linarith only [hs]

private theorem zig_triangle (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (ht : ∀ a b d, c a d ≤ c a b + c b d) (y z a : V) (R : List V) :
    pathCost c y (zig (a :: R)) z ≤ c y a + c a z + 2 * line c (a :: R) := by
  induction R generalizing y z a with
  | nil => simp [zig, line, pathCost]
  | cons b R ih =>
    rw [zig, pathCost, pathCost_reverse c hc, List.reverse_reverse, line]
    have h := ih z a b
    rw [hc b a] at h
    have h' := ht z a b
    rw [hc z a] at h'
    linarith

/-- A connector costs at most a return along the same edges. -/
theorem link_triangle (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (ht : ∀ a b d, c a d ≤ c a b + c b d) (r y z : V) (I : List V) (hi : I ≠ []) :
    link c y z I ≤ c y (I.headD r) + c (I.headD r) z + 2 * line c I := by
  obtain ⟨a, R, rfl⟩ := List.exists_cons_of_ne_nil hi
  rw [link, List.headD_cons, ← pathCost_reverse c hc z (zig (a :: R)) y]
  have h := zig_triangle c hc ht z y a R
  rw [hc z a, hc a y] at h
  linarith [zig_triangle c hc ht y z a R]

/-- Close one exterior path by a through traversal or by a return from one end. -/
theorem one_path [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (ht : ∀ a b d, c a d ≤ c a b + c b d)
    (r : V) (m : ℝ) (hmin : ∀ l, IsTour r l → m ≤ pathCost c r l r)
    (I J : List V) (hi : I ≠ []) (hj : J ≠ [])
    (hn : (J ++ I).Nodup) (hall : ∀ v : V, v ∈ J ++ I) :
    (m ≤ line c J + c (J.getLast?.getD r) (I.getLast?.getD r) +
      c (I.headD r) (J.headD r) + line c I) ∧
    (m ≤ line c J + c (J.getLast?.getD r) (I.headD r) +
      c (I.headD r) (J.headD r) + 2 * line c I) ∧
    (m ≤ line c J + c (J.getLast?.getD r) (I.getLast?.getD r) +
      c (I.getLast?.getD r) (J.headD r) + 2 * line c I) := by
  have low (A : List V) (hA : A.Perm I) : m ≤ cycleCost c (J ++ A) :=
    lower_cycle c r m hmin (J ++ I) _ hn hall (hA.append_left J) (by simp [hj])
  have back (A : List V) (hA : A.Perm I) :
      m ≤ line c J + c (J.getLast?.getD r) (A.headD r) +
        c (A.headD r) (J.headD r) + 2 * line c A := by
    have h := low (zig A) ((zig_perm A).trans hA)
    have hne : A ≠ [] := by
      intro hnil
      rw [hnil] at hA
      exact hi hA.symm.eq_nil
    obtain ⟨a, R, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨y, W, rfl⟩ := List.exists_cons_of_ne_nil hj
    simp only [List.cons_append, cycleCost] at h
    have e := pathCost_tail_append c r y (y :: W) (zig (a :: R)) (by simp)
    simp only [List.headD_cons, List.tail_cons] at e ⊢
    rw [e] at h
    linarith only [h, zig_triangle c hc ht ((y :: W).getLast?.getD r) y a R]
  refine ⟨?_, back I (.refl _), ?_⟩
  · have h := low I.reverse (List.reverse_perm I)
    have e := cycleCost_blocks c hc r J [] I [] hj hi
    simp only [List.append_nil, pathCost] at e
    linarith
  · have h := back I.reverse (List.reverse_perm I)
    have he : I.reverse.headD r = I.getLast?.getD r := by
      rw [← List.dropLast_append_getLast hi]
      simp [List.headD]
    rwa [he, line_reverse c hc] at h

#print axioms one_path
#print axioms splice_bound
#print axioms rail_tour

end

end RailMixture
