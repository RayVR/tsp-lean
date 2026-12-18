import RealTourExchange

/-!
# Zigzag connectors on a rail

The even positions increase, then the odd positions decrease.
The mean of the two orientations gives symmetric endpoint charges.
-/

namespace RailMixture

open Finset TSPRealTours

noncomputable section

variable {V : Type}

/-- The first vertex precedes the zigzag of the tail in the opposite order. -/
def zig : List V → List V
  | [] => []
  | a :: L => a :: (zig L).reverse

/-- The cost of consecutive pairs. -/
def line (c : V → V → ℝ) : List V → ℝ
  | a :: b :: L => c a b + line c (b :: L)
  | _ => 0

/-- The cost of pairs at distance two. -/
def skip (c : V → V → ℝ) : List V → ℝ
  | a :: b :: d :: L => c a d + skip c (b :: d :: L)
  | _ => 0

/-- The mean cost of the two orientations of a zigzag connector. -/
def link (c : V → V → ℝ) (y z : V) (L : List V) : ℝ :=
  (pathCost c y (zig L) z + pathCost c y (zig L).reverse z) / 2

/-- A weighted sum of skipped pairs on all prefixes. -/
private def weightedSkip (c : V → V → ℝ) : List V → ℝ
  | a :: b :: d :: L => (L.length + 1 : ℝ) * c a d + weightedSkip c (b :: d :: L)
  | _ => 0

/-- The sum of all prefix connectors. -/
private def prefixLinks (c : V → V → ℝ) (y z : V) (L : List V) : ℝ :=
  ∑ q ∈ range (L.length + 1), link c y z (L.take q)

/-- The last consecutive pair in a list. -/
private def lastPair (c : V → V → ℝ) : List V → ℝ
  | a :: b :: [] => c a b
  | _ :: b :: d :: L => lastPair c (b :: d :: L)
  | _ => 0

/-- The new skipped pair when a point is appended. -/
private def endSkip (c : V → V → ℝ) : List V → V → ℝ
  | a :: _ :: [], d => c a d
  | _ :: b :: e :: L, d => endSkip c (b :: e :: L) d
  | _, _ => 0

theorem zig_perm (L : List V) : (zig L).Perm L := by
  induction L with
  | nil => simp [zig]
  | cons a L ih =>
      exact (List.Perm.cons a ((List.reverse_perm (zig L)).trans ih))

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

theorem line_reverse (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (L : List V) : line c L.reverse = line c L := by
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

private theorem zig_last {a b : V} (L : List V) :
    (zig (a :: b :: L)).getLast? = some b := by
  simp only [zig, List.reverse_cons, List.reverse_reverse]
  rw [List.getLast?_cons, List.getLast?_concat]
  simp

private theorem line_zig_step (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (a b d : V) (L : List V) :
    line c (zig (a :: b :: d :: L)) = c a d + line c (zig (b :: d :: L)) := by
  obtain ⟨K, hK⟩ := List.getLast?_eq_some_iff.mp (zig_last (a := b) (b := d) L)
  rw [zig, hK, List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, line]
  have hr := line_reverse c hc (K ++ [d])
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] at hr
  rw [hr, ← hK]

private theorem line_zig (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a) :
    ∀ L : List V, line c (zig L) = skip c L + lastPair c L := by
  intro L
  induction L with
  | nil => simp [zig, line, skip, lastPair]
  | cons a L ih =>
      cases L with
      | nil => simp [zig, line, skip, lastPair]
      | cons b L =>
          cases L with
          | nil => simp [zig, line, skip, lastPair]
          | cons d L =>
              rw [line_zig_step c hc, ih]
              simp only [skip, lastPair]
              ring

theorem link_nil (c : V → V → ℝ) (y z : V) :
    link c y z [] = c y z := by simp [link, zig, pathCost]

private theorem link_singleton (c : V → V → ℝ) (y z a : V) :
    link c y z [a] = c y a + c a z := by simp [link, zig, pathCost]

private theorem link_long (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (y z a b : V) (L : List V) :
    link c y z (a :: b :: L) = line c (zig (a :: b :: L)) +
      (c y a + c a z + c y b + c b z) / 2 := by
  have hpath (u w d : V) (K : List V) :
      pathCost c u (d :: K) w = c u d + line c (d :: K) +
        c ((d :: K).getLast (by simp)) w := by
    induction K generalizing u d with
    | nil => simp [pathCost, line]
    | cons e K ih =>
        rw [pathCost, line, ih]
        cases K <;> simp [add_assoc]
  obtain ⟨K, hK⟩ := List.getLast?_eq_some_iff.mp (zig_last (a := a) (b := b) L)
  have hfirst : zig (a :: b :: L) = a :: (zig (b :: L)).reverse := rfl
  have hrev : (zig (a :: b :: L)).reverse = b :: K.reverse := by
    rw [hK, List.reverse_append]
    simp
  unfold link
  rw [hrev, hfirst, hpath, hpath]
  have hlastFirst :
      ((a :: (zig (b :: L)).reverse).getLast (by simp)) = b := by
    have hz := zig_last (a := a) (b := b) L
    rw [hfirst] at hz
    apply Option.some.inj
    rw [← List.getLast?_eq_getLast]
    exact hz
  have hlastSecond : ((b :: K.reverse).getLast (by simp)) = a := by
    have hKne : K ≠ [] := by
      intro hnil
      have hlen := (zig_perm (a :: b :: L)).length_eq
      rw [hK, hnil] at hlen
      simp at hlen
    cases K with
    | nil => exact (hKne rfl).elim
    | cons d K' =>
        have hda : d = a := by
          have hz := congrArg List.head? hK
          symm
          simpa [zig] using hz
        subst d
        simp
  have hlines : line c (b :: K.reverse) =
      line c (a :: (zig (b :: L)).reverse) := by
    calc
      line c (b :: K.reverse) = line c (zig (a :: b :: L)).reverse := by rw [hrev]
      _ = line c (zig (a :: b :: L)) := line_reverse c hc _
      _ = line c (a :: (zig (b :: L)).reverse) := by rw [hfirst]
  rw [hlastFirst, hlastSecond]
  rw [hlines]
  ring

private theorem weightedSkip_append_singleton (c : V → V → ℝ)
    (L : List V) (a : V) :
    weightedSkip c (L ++ [a]) = weightedSkip c L + skip c (L ++ [a]) := by
  induction L with
  | nil => simp [weightedSkip, skip]
  | cons b L ih =>
      cases L with
      | nil => simp [weightedSkip, skip]
      | cons d L =>
          cases L with
          | nil => simp [weightedSkip, skip]
          | cons e L =>
              simp only [List.cons_append, weightedSkip, skip, List.length_cons]
              rw [show d :: e :: (L ++ [a]) = (d :: e :: L) ++ [a] by simp]
              rw [ih]
              simp only [List.length_append, List.length_singleton]
              push_cast
              ring

private theorem prefixLinks_append_singleton (c : V → V → ℝ) (y z : V)
    (L : List V) (a : V) :
    prefixLinks c y z (L ++ [a]) =
      prefixLinks c y z L + link c y z (L ++ [a]) := by
  unfold prefixLinks
  simp only [List.length_append, List.length_singleton]
  rw [Nat.add_assoc, Finset.sum_range_succ]
  have hlen : L.length + 1 = (L ++ [a]).length := by simp
  rw [hlen, List.take_length]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  have hq' := Finset.mem_range.mp hq
  rw [List.take_append_of_le_length (by omega)]

private theorem lastPair_append_singleton (c : V → V → ℝ)
    (L : List V) (d : V) :
    lastPair c (L ++ [d]) =
      match L.getLast? with
      | none => 0
      | some a => c a d := by
  induction L with
  | nil => simp [lastPair]
  | cons a L ih =>
      cases L with
      | nil => simp [lastPair]
      | cons b L =>
          cases L with
          | nil => simp [lastPair]
          | cons e L =>
              simp only [List.cons_append, lastPair, List.getLast?_cons]
              simpa [List.getLast?_cons] using ih

private theorem line_append_singleton_long (c : V → V → ℝ)
    (a b : V) (L : List V) (d : V) :
    line c ((a :: b :: L) ++ [d]) =
      line c (a :: b :: L) + lastPair c ((a :: b :: L) ++ [d]) := by
  rw [line_append_singleton, lastPair_append_singleton]

private theorem prefixLinks_formula (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a) (y z a b : V) (L : List V) :
    prefixLinks c y z (a :: b :: L) =
      c y z + (1 + ((L.length + 1 : ℕ) : ℝ) / 2) * (c y a + c a z) +
      (((L.length + 1 : ℕ) : ℝ) / 2) * (c y b + c b z) +
      line c (a :: b :: L) + weightedSkip c (a :: b :: L) := by
  induction L using List.reverseRecOn with
  | nil =>
      simp only [prefixLinks, List.length_cons, List.length_nil, Nat.zero_add,
        Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
        List.take_zero, List.take_succ_cons, link_nil, link_singleton]
      rw [link_long c hc, line_zig c hc]
      simp [line, skip, lastPair, weightedSkip]
      ring
  | append_singleton L d ih =>
      rw [show a :: b :: (L ++ [d]) = (a :: b :: L) ++ [d] by simp]
      rw [prefixLinks_append_singleton, ih]
      have hws := weightedSkip_append_singleton c (a :: b :: L) d
      have hline := line_append_singleton_long c a b L d
      simp only [List.cons_append] at hws hline ⊢
      rw [link_long c hc, line_zig c hc, hws, hline]
      simp only [List.length_append, List.length_singleton]
      push_cast
      ring

private theorem endSkip_append_pair (c : V → V → ℝ)
    (L : List V) (a b d : V) : endSkip c (L ++ [a, b]) d = c a d := by
  induction L with
  | nil => simp [endSkip]
  | cons e L ih =>
      cases L with
      | nil => simp [endSkip]
      | cons f L =>
          cases L with
          | nil => simp [endSkip]
          | cons g L =>
              simp only [List.cons_append, endSkip]
              simpa only [List.cons_append] using ih

private theorem skip_append_singleton (c : V → V → ℝ)
    (L : List V) (d : V) :
    skip c (L ++ [d]) = skip c L + endSkip c L d := by
  induction L with
  | nil => simp [skip, endSkip]
  | cons a L ih =>
      cases L with
      | nil => simp [skip, endSkip]
      | cons b L =>
          cases L with
          | nil => simp [skip, endSkip]
          | cons e L =>
              change c a e + skip c ((b :: e :: L) ++ [d]) =
                c a e + skip c (b :: e :: L) + endSkip c (b :: e :: L) d
              rw [ih]
              ring

private theorem skip_reverse (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a) :
    ∀ L : List V, skip c L.reverse = skip c L := by
  intro L
  induction L with
  | nil => simp [skip]
  | cons a L ih =>
      cases L with
      | nil => simp [skip]
      | cons b L =>
          cases L with
          | nil => simp [skip]
          | cons e L =>
              rw [List.reverse_cons, skip_append_singleton, ih]
              rw [show (b :: e :: L).reverse = L.reverse ++ [e, b] by simp,
                endSkip_append_pair]
              simp only [skip]
              rw [hc e a]
              ring

private theorem weightedSkip_reverse_sum (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a) :
    ∀ L : List V,
      weightedSkip c L + weightedSkip c L.reverse =
        ((L.length - 1 : ℕ) : ℝ) * skip c L := by
  intro L
  induction L with
  | nil => simp [weightedSkip, skip]
  | cons a L ih =>
      cases L with
      | nil => simp [weightedSkip, skip]
      | cons b L =>
          cases L with
          | nil => simp [weightedSkip, skip]
          | cons e L =>
              rw [List.reverse_cons, weightedSkip_append_singleton,
                skip_append_singleton, skip_reverse c hc]
              have hend : endSkip c (b :: e :: L).reverse a = c e a := by
                rw [show (b :: e :: L).reverse = L.reverse ++ [e, b] by simp,
                  endSkip_append_pair]
              rw [hend]
              simp only [weightedSkip, skip, List.length_cons]
              rw [hc e a]
              have hlen : (b :: e :: L).length - 1 = L.length + 1 := by simp
              rw [hlen] at ih
              push_cast
              push_cast at ih
              linear_combination ih

private theorem reflectedPrefixLinks (c : V → V → ℝ) (y z : V)
    (L : List V) :
    (∑ q ∈ range (L.length + 1), link c y z (L.take (L.length - q))) =
      prefixLinks c y z L := by
  unfold prefixLinks
  simpa using Finset.sum_range_reflect
    (f := fun q => link c y z (L.take q)) (n := L.length + 1)

/-- Sum all prefix and suffix connectors on a rail. -/
theorem connector_sum (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (y z w t a₀ a₁ aPen aLast : V) (L R S : List V) (N : ℕ)
    (hN : L.length = N) (h2 : 2 ≤ N)
    (hfront : L = a₀ :: a₁ :: R)
    (hback : L.reverse = aLast :: aPen :: S) :
    (∑ q ∈ range (N + 1),
      (link c y z (L.take q) + link c w t (L.reverse.take (N - q)))) =
      c y z + c w t +
      (1 + (((N - 1 : ℕ) : ℝ) / 2)) *
        (c y a₀ + c a₀ z + c w aLast + c aLast t) +
      ((((N - 1 : ℕ) : ℝ) / 2)) *
        (c y a₁ + c a₁ z + c w aPen + c aPen t) +
      2 * line c L + ((N - 1 : ℕ) : ℝ) * skip c L := by
  subst N
  have hlenRS : S.length = R.length := by
    have hlen := congrArg List.length hback
    rw [hfront] at hlen
    symm
    simpa using hlen
  have hline := line_reverse c hc L
  rw [hback] at hline
  have hweighted := weightedSkip_reverse_sum c hc L
  rw [hback] at hweighted
  rw [hfront] at hback hline hweighted
  rw [Finset.sum_add_distrib]
  change prefixLinks c y z L +
      (∑ q ∈ range (L.length + 1),
        link c w t (L.reverse.take (L.length - q))) = _
  have hreflect := reflectedPrefixLinks c w t L.reverse
  simp only [List.length_reverse] at hreflect
  rw [hreflect]
  rw [hfront, prefixLinks_formula c hc]
  rw [hback, prefixLinks_formula c hc]
  rw [hlenRS]
  rw [hline]
  simp only [List.length_cons]
  have hlenmain : (a₀ :: a₁ :: R).length - 1 = R.length + 1 := by simp
  rw [hlenmain] at hweighted
  push_cast
  push_cast at hweighted
  linear_combination hweighted

/-- Sum the mean costs for all split positions. -/
theorem connector_sum_default (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a) (r y z w t : V)
    (L : List V) (hL : 2 ≤ L.length) :
    (∑ q ∈ range (L.length + 1),
      (link c y z (L.take q) + link c w t (L.drop q).reverse)) =
      c y z + c w t +
      (1 + (((L.length - 1 : ℕ) : ℝ) / 2)) *
        (c y (L.headD r) + c (L.headD r) z +
          c w (L.getLast?.getD r) + c (L.getLast?.getD r) t) +
      ((((L.length - 1 : ℕ) : ℝ) / 2)) *
        (c y ((L.drop 1).headD r) + c ((L.drop 1).headD r) z +
          c w ((L.reverse.drop 1).headD r) +
          c ((L.reverse.drop 1).headD r) t) +
      2 * line c L + ((L.length - 1 : ℕ) : ℝ) * skip c L := by
  have ends (A : List V) (hA : 2 ≤ A.length) : ∃ a b R, A = a :: b :: R := by
    match A with
    | [] | [_] => simp at hA
    | a :: b :: R => exact ⟨a, b, R, rfl⟩
  obtain ⟨a₀, a₁, R, hfront⟩ := ends L hL
  obtain ⟨aLast, aPen, S, hback⟩ := ends L.reverse (by simpa using hL)
  have hsum := connector_sum c hc y z w t a₀ a₁ aPen aLast L R S L.length
    rfl hL hfront hback
  have ha₀ : a₀ = L.headD r := by rw [hfront]; rfl
  have ha₁ : a₁ = (L.drop 1).headD r := by rw [hfront]; rfl
  have hrevhead : L.reverse.headD r = L.getLast?.getD r := by
    have hne : L ≠ [] := by intro h; simp [h] at hL
    rw [← List.dropLast_append_getLast hne]
    simp [List.headD]
  have haLast : aLast = L.getLast?.getD r := by
    rw [← hrevhead, hback]
    rfl
  have haPen : aPen = (L.reverse.drop 1).headD r := by
    rw [hback]
    rfl
  rw [ha₀, ha₁, haLast, haPen] at hsum
  simpa only [List.reverse_drop] using hsum

#print axioms connector_sum_default
#print axioms zig_perm
#print axioms connector_sum

end

end RailMixture
