import ZigzagConnector
import TourArcs

/-!
# Tours on three rails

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

private theorem line_append_singleton (c : V → V → ℝ) (L : List V) (a : V) :
    line c (L ++ [a]) = line c L +
      match L.getLast? with
      | none => 0
      | some b => c b a := by
  induction L with
  | nil => simp [line]
  | cons b L ih =>
      cases L with
      | nil => simp [line]
      | cons d L =>
          simp only [List.cons_append, line]
          change c b d + line c ((d :: L) ++ [a]) = _
          rw [ih]
          cases L <;> simp <;> ring

private theorem line_reverse (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a) (L : List V) :
    line c L.reverse = line c L := by
  induction L with
  | nil => simp [line]
  | cons a L ih =>
      cases L with
      | nil => simp [line]
      | cons b L =>
          rw [List.reverse_cons, line_append_singleton, ih]
          simp only [List.getLast?_reverse, List.head?_cons, line]
          rw [hc b a]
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
    (I J K : List V) (hJ : 2 ≤ J.length) (hK : 2 ≤ K.length)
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
  have hJne : J ≠ [] := by intro h; simp [h] at hJ
  have hKne : K ≠ [] := by intro h; simp [h] at hK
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
      have := List.Perm.length_eq (full_perm A B hA hB)
      rw [he] at this
      simp at this
      omega)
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

#print axioms rail_tour

end

end RailMixture
