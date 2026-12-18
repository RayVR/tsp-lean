import PrismSharpPrice

/-!
Lower bounds on an odd two-layer prism from vertical-gap correlation.
-/

namespace PrismUnpriced

open LiteralLifting LiftedSubtour PrismSigned PrismDefect PrismPrice PrismSharpPrice

section Definitions

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Pairwise vertical gap at indices `u` and `i` on layer `b` for arc set `S`. -/
def pairVertGap (m : Finset (P I × P I) → ℝ) (b : Bool)
    (S : Finset (P I × P I)) (u i : I) : ℝ :=
  eval m S [vertArc b u, vertArc b i]

/-- Signed budget for the unit-weight deficiency bound at parameter `d`. -/
def combBudget (d : ℕ) : ℕ :=
  d + d / 2

/-- Signed budget for the unpriced cost bound at parameter `d`. -/
def unpricedBudget (d : ℕ) : ℕ :=
  d + (d - 1) / 2

end Definitions

section Helpers

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem sum_prism_layers (f : P I → ℝ) (b : Bool) :
    ∑ v : P I, f v = (∑ j : I, f (j, b)) + ∑ j : I, f (j, !b) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  cases b
  · exact add_comm _ _
  · rfl

omit [Fintype I] in
private theorem sum_offdiag_swap (R : Finset I) (F : I → I → ℝ) :
    ∑ u ∈ R, ∑ i ∈ R.erase u, F u i = ∑ u ∈ R, ∑ i ∈ R.erase u, F i u := by
  have h1 : ∀ u ∈ R, ∑ i ∈ R.erase u, F u i = ∑ i ∈ R, if i ≠ u then F u i else 0 := by
    intro u _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp [Finset.mem_erase, and_comm]
  have h2 : ∀ u ∈ R, ∑ i ∈ R.erase u, F i u = ∑ i ∈ R, if i ≠ u then F i u else 0 := by
    intro u _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp [Finset.mem_erase, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : u = i <;> simp [h, eq_comm]

omit [Fintype I] in
private theorem sum_triple_erase_swap (A : Finset I) (F : I → I → I → ℝ) :
    ∑ v ∈ A, ∑ i ∈ A.erase v, ∑ j ∈ (A.erase v).erase i, F v i j =
      ∑ i ∈ A, ∑ j ∈ A.erase i, ∑ v ∈ (A.erase i).erase j, F v i j := by
  have hL :
      ∑ v ∈ A, ∑ i ∈ A.erase v, ∑ j ∈ (A.erase v).erase i, F v i j =
        ∑ v ∈ A, ∑ i ∈ A, ∑ j ∈ A, if i ≠ v ∧ j ≠ i ∧ j ≠ v then F v i j else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hinner :
        ∀ i ∈ A.erase v,
          ∑ j ∈ (A.erase v).erase i, F v i j =
            ∑ j ∈ A, if j ≠ i ∧ j ≠ v then F v i j else 0 := by
      intro i _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl hinner]
    rw [show A.erase v = A.filter (fun i => i ≠ v) from by
      ext i; simp [Finset.mem_erase, and_comm]]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hiv : i ≠ v
    · simp [hiv]
    · simp [hiv]
  have hR :
      ∑ i ∈ A, ∑ j ∈ A.erase i, ∑ v ∈ (A.erase i).erase j, F v i j =
        ∑ i ∈ A, ∑ j ∈ A, ∑ v ∈ A, if i ≠ v ∧ j ≠ i ∧ j ≠ v then F v i j else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner :
        ∀ j ∈ A.erase i,
          ∑ v ∈ (A.erase i).erase j, F v i j =
            ∑ v ∈ A, if v ≠ j ∧ v ≠ i then F v i j else 0 := by
      intro j _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v
      simp only [Finset.mem_erase, Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl hinner]
    rw [show A.erase i = A.filter (fun j => j ≠ i) from by
      ext j; simp [Finset.mem_erase, and_comm]]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j ≠ i
    · rw [if_pos hji]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hiv : i ≠ v <;> by_cases hjv : j ≠ v <;> simp [hji, hiv, hjv, ne_comm]
    · simp [hji]
  rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

omit [Fintype I] in
private theorem sum_triple_erase_const (R : Finset I) (F : I → I → ℝ) :
    ∑ u ∈ R, ∑ i ∈ R.erase u, ∑ j ∈ (R.erase u).erase i, F i j =
      ((R.card - 2 : ℕ) : ℝ) * ∑ i ∈ R, ∑ j ∈ R.erase i, F i j := by
  rw [sum_triple_erase_swap R (fun _ i j => F i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hcard : ((R.erase i).erase j).card = R.card - 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi]
    omega
  rw [Finset.sum_const, nsmul_eq_mul, hcard]

private theorem row_sum_eq
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card ≤ L) (u : I) :
    ∑ v : I, horiz m b S u v = m S + vertGap m b S u - diag m b S u := by
  have hF : feasible (m S) (fun p q => m (insert (p, q) S)) :=
    hfeas S [] (by simpa using hS)
  have hrow : ∑ w : P I, m (insert ((u, b), w) S) = 2 * m S := hF.row_sum (u, b)
  rw [sum_prism_layers (fun w => m (insert ((u, b), w) S)) b] at hrow
  have hother :
      m (insert (vertArc b u) S) + diag m b S u =
        ∑ j : I, m (insert ((u, b), (j, !b)) S) :=
    Finset.add_sum_erase Finset.univ (fun j => m (insert ((u, b), (j, !b)) S))
      (Finset.mem_univ u)
  rw [← hother] at hrow
  have h1 :
      ∑ v : I, horiz m b S u v =
        2 * m S - (m (insert (vertArc b u) S) + diag m b S u) :=
    eq_sub_of_add_eq hrow
  rw [h1, two_mul, vertGap, ← sub_sub, add_sub_assoc]

private theorem boundary_erase_erase
    (m : Finset (P I × P I) → ℝ) (b : Bool) (c : Finset (P I × P I))
    {R : Finset I} {u v : I} (hu : u ∈ R) (hv : v ∈ R.erase u) (i : I) :
    boundary m b c ((R.erase u).erase v) i =
      boundary m b c R i + horiz m b c i u + horiz m b c i v := by
  have hne : v ≠ u := (Finset.mem_erase.mp hv).1
  have hvR : v ∈ R := (Finset.mem_erase.mp hv).2
  have hcompl : ((R.erase u).erase v)ᶜ = insert v (insert u Rᶜ) := by
    ext w
    simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
    by_cases hwv : w = v <;> by_cases hwu : w = u <;> simp [hwv, hwu]
  have hvnot : v ∉ insert u Rᶜ := by
    simp [hne, hvR]
  have hunot : u ∉ Rᶜ := by
    simp [hu]
  unfold boundary
  rw [hcompl, Finset.sum_insert hvnot, Finset.sum_insert hunot]
  ring

private theorem sum_horiz_le_vertGap
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {c : Finset (P I × P I)} (hc : c.card ≤ L) {S' : Finset I} {a b' : I}
    (hb' : b' ∉ S') (hfull : horiz m b c a b' = m c) :
    ∑ i ∈ S', horiz m b c i a ≤ vertGap m b c a := by
  have hF : feasible (m c) (fun p q => m (insert (p, q) c)) :=
    hfeas c [] (by simpa using hc)
  have hsub : S' ⊆ Finset.univ.erase b' := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun heq => hb' (heq ▸ hi), Finset.mem_univ i⟩
  have hsymm : ∑ i ∈ S', horiz m b c i a = ∑ i ∈ S', horiz m b c a i :=
    Finset.sum_congr rfl fun i _ => hF.symm (i, b) (a, b)
  have hle : ∑ i ∈ S', horiz m b c a i ≤ ∑ i ∈ Finset.univ.erase b', horiz m b c a i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hF.nonneg_x (a, b) (i, b)
  have hsplit :
      horiz m b c a b' + ∑ i ∈ Finset.univ.erase b', horiz m b c a i =
        ∑ i : I, horiz m b c a i :=
    Finset.add_sum_erase Finset.univ (fun i => horiz m b c a i) (Finset.mem_univ b')
  have hrow : ∑ i : I, horiz m b c a i = m c + vertGap m b c a - diag m b c a :=
    row_sum_eq m L b hfeas hc a
  have hrem : ∑ i ∈ Finset.univ.erase b', horiz m b c a i = vertGap m b c a - diag m b c a := by
    rw [hfull, hrow, add_sub_assoc] at hsplit
    exact add_left_cancel hsplit
  have hdiag : 0 ≤ diag m b c a :=
    Finset.sum_nonneg fun j _ => hF.nonneg_x (a, b) (j, !b)
  rw [hsymm]
  exact le_trans hle (hrem ▸ sub_le_self _ hdiag)

private theorem mass_add_vertGap_eq
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card ≤ L) {R : Finset I} {u : I} (hu : u ∈ R) :
    m S + vertGap m b S u =
      boundary m b S R u + ∑ v ∈ R.erase u, m (horizChild b S u v) := by
  have hF : feasible (m S) (fun p q => m (insert (p, q) S)) :=
    hfeas S [] (by simpa using hS)
  have hrow := row_sum_eq m L b hfeas hS u
  have hpart :
      ∑ v : I, horiz m b S u v =
        (∑ v ∈ Rᶜ, horiz m b S u v) + ∑ v ∈ R.erase u, m (horizChild b S u v) := by
    have hcompl := Finset.sum_add_sum_compl R (fun v => horiz m b S u v)
    have herase := Finset.add_sum_erase R (fun v => horiz m b S u v) hu
    dsimp only at herase
    have hdiag0 : horiz m b S u u = 0 := hF.diag (u, b)
    rw [hdiag0, zero_add] at herase
    rw [← hcompl, ← herase, add_comm]
    rfl
  unfold boundary
  linarith

private theorem sum_horizChild_insert_le
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ L)
    (u : I) (A : Finset I) (e : P I × P I) :
    ∑ v ∈ A, m (insert e (horizChild b S u v)) ≤
      m (insert e S) + eval m (insert e S) [vertArc b u] := by
  set T : Finset (P I × P I) := insert e S
  have hT : T.card ≤ L := le_trans (Finset.card_insert_le e S) hS
  have hF : feasible (m T) (fun p q => m (insert (p, q) T)) :=
    hfeas T [] (by simpa using hT)
  have hcongr : ∑ v ∈ A, m (insert e (horizChild b S u v)) = ∑ v ∈ A, horiz m b T u v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [horizChild, horiz, T]
    rw [Finset.insert_comm]
  have hsub : ∑ v ∈ A, horiz m b T u v ≤ ∑ v : I, horiz m b T u v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun v _ _ => hF.nonneg_x (u, b) (v, b)
  have hdiag : 0 ≤ diag m b T u :=
    Finset.sum_nonneg fun j _ => hF.nonneg_x (u, b) (j, !b)
  have hrow := row_sum_eq m L b hfeas hT u
  have heval : eval m T [vertArc b u] = vertGap m b T u := by
    simp [eval, vertGap]
  rw [hcongr, heval]
  linarith

private theorem sum_horizChild_boundary_le
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ L)
    (R : Finset I) (u : I) (A : Finset I) (i : I) :
    ∑ v ∈ A, boundary m b (horizChild b S u v) R i ≤
      boundary m b S R i + boundaryVertGap m b S R i u := by
  have hd :
      ∑ v ∈ A, diag m b (horizChild b S u v) i ≤
        diag m b S i +
          ∑ j ∈ Finset.univ.erase i, eval m (insert (diagArc b i j) S) [vertArc b u] := by
    unfold diag
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ =>
      sum_horizChild_insert_le m L b hfeas hS u A (diagArc b i j)
  have hh :
      ∑ v ∈ A, ∑ w ∈ Rᶜ, horiz m b (horizChild b S u v) i w ≤
        (∑ w ∈ Rᶜ, horiz m b S i w) +
          ∑ w ∈ Rᶜ, eval m (insert (horizArc b i w) S) [vertArc b u] := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ =>
      sum_horizChild_insert_le m L b hfeas hS u A (horizArc b i w)
  unfold boundary boundaryVertGap
  rw [Finset.sum_add_distrib]
  linarith

private theorem sum_horizChild_vertGap_eq
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ L)
    {R : Finset I} {u : I} (hu : u ∈ R) (i : I) :
    ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) i =
      vertGap m b S i + pairVertGap m b S u i - boundaryVertGap m b S R u i := by
  have hFi := hfeas S [vertArc b i] (by simpa using hS)
  have hrow :
      ∑ w : P I, eval m (insert ((u, b), w) S) [vertArc b i] = 2 * eval m S [vertArc b i] :=
    hFi.row_sum (u, b)
  rw [sum_prism_layers (fun w => eval m (insert ((u, b), w) S) [vertArc b i]) b] at hrow
  have hsame :
      ∑ v : I, eval m (insert ((u, b), (v, b)) S) [vertArc b i] =
        (∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) i) +
          ∑ w ∈ Rᶜ, eval m (insert (horizArc b u w) S) [vertArc b i] := by
    have hcompl := Finset.sum_add_sum_compl R
      (fun v => eval m (insert ((u, b), (v, b)) S) [vertArc b i])
    have herase := Finset.add_sum_erase R
      (fun v => eval m (insert ((u, b), (v, b)) S) [vertArc b i]) hu
    dsimp only at herase
    have hdiag0 : eval m (insert ((u, b), (u, b)) S) [vertArc b i] = 0 := hFi.diag (u, b)
    rw [hdiag0, zero_add] at herase
    rw [← hcompl, ← herase]
    rfl
  have hother :
      ∑ j : I, eval m (insert ((u, b), (j, !b)) S) [vertArc b i] =
        eval m (insert (vertArc b u) S) [vertArc b i] +
          ∑ j ∈ Finset.univ.erase u, eval m (insert (diagArc b u j) S) [vertArc b i] :=
    (Finset.add_sum_erase Finset.univ
      (fun j => eval m (insert ((u, b), (j, !b)) S) [vertArc b i]) (Finset.mem_univ u)).symm
  have hpair :
      pairVertGap m b S u i =
        vertGap m b S i - eval m (insert (vertArc b u) S) [vertArc b i] := by
    simp [pairVertGap, eval, vertGap]
  have heval_i : eval m S [vertArc b i] = vertGap m b S i := by
    simp [eval, vertGap]
  rw [hsame, hother, heval_i] at hrow
  unfold boundaryVertGap
  linarith

private theorem sum_horizChild_vertGap_self_le
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ L)
    (A : Finset I) (u : I) :
    ∑ v ∈ A, vertGap m b (horizChild b S u v) u ≤ 2 * vertGap m b S u := by
  have hFu := hfeas S [vertArc b u] (by simpa using hS)
  have hrow := hFu.row_sum (u, b)
  rw [sum_prism_layers (fun w => eval m (insert ((u, b), w) S) [vertArc b u]) b] at hrow
  have hother : 0 ≤ ∑ j : I, eval m (insert ((u, b), (j, !b)) S) [vertArc b u] :=
    Finset.sum_nonneg fun j _ => hFu.nonneg_x (u, b) (j, !b)
  have hsub :
      ∑ v ∈ A, vertGap m b (horizChild b S u v) u ≤
        ∑ v : I, eval m (insert ((u, b), (v, b)) S) [vertArc b u] := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) ?_
    intro v _ _
    exact hFu.nonneg_x (u, b) (v, b)
  have heval_u : eval m S [vertArc b u] = vertGap m b S u := by
    simp [eval, vertGap]
  rw [heval_u] at hrow
  linarith

private theorem vertGap_horizChild_symm
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ L) (u i : I) :
    vertGap m b (horizChild b S u i) i = vertGap m b (horizChild b S i u) i := by
  have hFi := hfeas S [vertArc b i] (by simpa using hS)
  simpa [eval, vertGap, horizChild, horizArc] using hFi.symm (u, b) (i, b)

private theorem boundaryVertGap_nonneg
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ L) (R : Finset I) (i u : I) :
    0 ≤ boundaryVertGap m b S R i u := by
  have hFu := hfeas S [vertArc b u] (by simpa using hS)
  unfold boundaryVertGap
  exact add_nonneg
    (Finset.sum_nonneg fun j _ => hFu.nonneg_x (i, b) (j, !b))
    (Finset.sum_nonneg fun w _ => hFu.nonneg_x (i, b) (w, b))

private theorem sum_child_eval_le_insert_vert
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} {N : List (P I × P I)}
    (hbudget : S.card + N.length + 1 ≤ L) (u : I) (A : Finset I) :
    ∑ v ∈ A, eval m (child b S u v) N ≤ eval m (insert (vertArc b u) S) N := by
  set S' : Finset (P I × P I) := insert (vertArc b u) S
  have hcard' : S'.card + N.length ≤ L := by
    have hle : S'.card ≤ S.card + 1 := Finset.card_insert_le (vertArc b u) S
    omega
  have hF' := hfeas S' N hcard'
  have hrow :
      (∑ v : I, eval m (insert ((u, b), (v, b)) S') N) +
        ∑ j : I, eval m (insert ((u, b), (j, !b)) S') N =
      2 * eval m S' N := by
    rw [← sum_prism_layers (fun w => eval m (insert ((u, b), w) S') N) b]
    exact hF'.row_sum (u, b)
  have hfix : insert ((u, b), (u, !b)) S' = S' :=
    Finset.insert_eq_of_mem (Finset.mem_insert_self (vertArc b u) S)
  have hother :
      eval m S' N ≤ ∑ j : I, eval m (insert ((u, b), (j, !b)) S') N := by
    have hsplit :=
      Finset.add_sum_erase Finset.univ
        (fun j => eval m (insert ((u, b), (j, !b)) S') N) (Finset.mem_univ u)
    dsimp only at hsplit
    rw [← hsplit, hfix]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ => hF'.nonneg_x (u, b) (j, !b))
  have hsum_all :
      ∑ v : I, eval m (insert ((u, b), (v, b)) S') N ≤ eval m S' N := by
    linarith
  have hsub :
      ∑ v ∈ A, eval m (child b S u v) N ≤
        ∑ v : I, eval m (insert ((u, b), (v, b)) S') N :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun v _ _ => hF'.nonneg_x (u, b) (v, b)
  exact le_trans hsub hsum_all

private theorem sum_child_pos_le
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 2 ≤ L)
    (u : I) (A : Finset I) (e : P I × P I) :
    ∑ v ∈ A, m (insert e (child b S u v)) ≤ m (insert e S) := by
  have hbudget : (insert e S).card + ([] : List (P I × P I)).length + 1 ≤ L := by
    have hle := Finset.card_insert_le e S
    simp only [List.length_nil, add_zero]
    omega
  have hmain := sum_child_eval_le_insert_vert m L b hfeas hbudget u A
  have hcongr :
      ∑ v ∈ A, m (insert e (child b S u v)) =
        ∑ v ∈ A, eval m (child b (insert e S) u v) [] := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [eval, child]
    rw [Finset.insert_comm e (horizArc b u v), Finset.insert_comm e (vertArc b u)]
  have hF := hfeas (insert e S) [] (by
    have hle := Finset.card_insert_le e S
    simp only [List.length_nil, add_zero]
    omega)
  have hmono : eval m (insert (vertArc b u) (insert e S)) [] ≤ m (insert e S) := by
    simpa [eval, vertArc] using hF.le_q (u, b) (u, !b)
  rw [hcongr]
  exact le_trans hmain hmono

private theorem sum_child_boundary_le
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 2 ≤ L)
    (R : Finset I) (u : I) (A : Finset I) (i : I) :
    ∑ v ∈ A, boundary m b (child b S u v) R i ≤ boundary m b S R i := by
  have hd : ∑ v ∈ A, diag m b (child b S u v) i ≤ diag m b S i := by
    unfold diag
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ =>
      sum_child_pos_le m L b hfeas hS u A (diagArc b i j)
  have hh :
      ∑ v ∈ A, ∑ w ∈ Rᶜ, horiz m b (child b S u v) i w ≤ ∑ w ∈ Rᶜ, horiz m b S i w := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ =>
      sum_child_pos_le m L b hfeas hS u A (horizArc b i w)
  unfold boundary
  rw [Finset.sum_add_distrib]
  exact add_le_add hd hh

private theorem sum_child_vertGap_le_sub_pair
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 2 ≤ L)
    (u : I) (A : Finset I) (i : I) :
    ∑ v ∈ A, vertGap m b (child b S u v) i ≤ vertGap m b S i - pairVertGap m b S u i := by
  have hbudget : S.card + ([vertArc b i] : List (P I × P I)).length + 1 ≤ L := by
    simp only [List.length_singleton]
    omega
  have hmain := sum_child_eval_le_insert_vert m L b hfeas hbudget u A
  have hpair :
      eval m (insert (vertArc b u) S) [vertArc b i] =
        vertGap m b S i - pairVertGap m b S u i := by
    simp [pairVertGap, eval, vertGap]
  have hcongr :
      ∑ v ∈ A, eval m (child b S u v) [vertArc b i] =
        ∑ v ∈ A, vertGap m b (child b S u v) i := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [eval, vertGap]
  rw [hcongr, hpair] at hmain
  exact hmain

private theorem sum_child_pairVertGap_le
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 3 ≤ L)
    (u : I) (A : Finset I) (i j : I) :
    ∑ v ∈ A, pairVertGap m b (child b S u v) i j ≤ pairVertGap m b S i j := by
  have hbudget : S.card + ([vertArc b i, vertArc b j] : List (P I × P I)).length + 1 ≤ L := by
    simp
    omega
  have hmain := sum_child_eval_le_insert_vert m L b hfeas hbudget u A
  have hF := hfeas S [vertArc b i, vertArc b j] (by simp; omega)
  have hmono :
      eval m (insert (vertArc b u) S) [vertArc b i, vertArc b j] ≤
        eval m S [vertArc b i, vertArc b j] :=
    hF.le_q (u, b) (u, !b)
  exact le_trans hmain hmono

private theorem insert_vert_le
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ L) (u : I) (e : P I × P I) :
    m (insert e (insert (vertArc b u) S)) ≤ m (insert e S) := by
  have hcard : (insert e S).card + ([] : List (P I × P I)).length ≤ L := by
    have hle := Finset.card_insert_le e S
    simp only [List.length_nil, add_zero]
    omega
  have hF := hfeas (insert e S) [] hcard
  rw [Finset.insert_comm]
  exact hF.le_q (u, b) (u, !b)

private theorem mass_le_split_vert
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ L) {R : Finset I} {u : I} (hu : u ∈ R) :
    m S ≤ vertGap m b S u + boundary m b S R u + ∑ v ∈ R.erase u, m (child b S u v) := by
  set S' : Finset (P I × P I) := insert (vertArc b u) S
  have hS' : S'.card ≤ L := le_trans (Finset.card_insert_le (vertArc b u) S) hS
  have hsplit := mass_add_vertGap_eq m L b hfeas hS' hu
  have hvg' : vertGap m b S' u = 0 := by
    rw [vertGap, Finset.insert_eq_of_mem (Finset.mem_insert_self (vertArc b u) S), sub_self]
  rw [hvg', add_zero] at hsplit
  have hdiag_le : diag m b S' u ≤ diag m b S u :=
    Finset.sum_le_sum fun j _ => insert_vert_le m L b hfeas hS u (diagArc b u j)
  have hcompl_le : ∑ w ∈ Rᶜ, horiz m b S' u w ≤ ∑ w ∈ Rᶜ, horiz m b S u w :=
    Finset.sum_le_sum fun w _ => insert_vert_le m L b hfeas hS u (horizArc b u w)
  have hbnd_le : boundary m b S' R u ≤ boundary m b S R u :=
    add_le_add hdiag_le hcompl_le
  have hmass : m S = vertGap m b S u + m S' := by
    rw [vertGap, sub_add_cancel]
  have hchild_eq :
      ∑ v ∈ R.erase u, m (horizChild b S' u v) = ∑ v ∈ R.erase u, m (child b S u v) := rfl
  linarith

private theorem step_horiz_pair
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (a : ℝ) (ha1 : 1 ≤ a) (k : ℕ)
    {R : Finset I} {S : Finset (P I × P I)}
    (hS : S.card + 1 ≤ L) (hcard : R.card = 2 * k + 3)
    (hih : ∀ u ∈ R, ∀ v ∈ R.erase u,
      m (horizChild b S u v) ≤
        ∑ i ∈ (R.erase u).erase v,
          (a * vertGap m b (horizChild b S u v) i +
            boundary m b (horizChild b S u v) ((R.erase u).erase v) i)) :
    m S ≤
      (∑ i ∈ R, (a * vertGap m b S i + boundary m b S R i)) +
        (a / (2 * (k : ℝ) + 3)) * ∑ u ∈ R, ∑ i ∈ R.erase u, pairVertGap m b S u i := by
  have ha0 : (0 : ℝ) ≤ a := le_trans zero_le_one ha1
  have hpivot : ∀ u ∈ R,
      m S + vertGap m b S u ≤
        (∑ i ∈ R, boundary m b S R i) +
          a * (∑ i ∈ R.erase u, vertGap m b S i) +
          a * (∑ i ∈ R.erase u, pairVertGap m b S u i) +
          (∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u) -
          (a - 1) * (∑ i ∈ R.erase u, vertGap m b (horizChild b S u i) i) +
          (∑ i ∈ R.erase u, boundaryVertGap m b S R i u) -
          a * (∑ i ∈ R.erase u, boundaryVertGap m b S R u i) := by
    intro u hu
    set A : Finset I := R.erase u
    have hchild : ∀ v ∈ A,
        m (horizChild b S u v) ≤
          vertGap m b (horizChild b S u v) u +
            vertGap m b (horizChild b S u v) v +
            (∑ i ∈ A.erase v, a * vertGap m b (horizChild b S u v) i) +
            ∑ i ∈ A.erase v, boundary m b (horizChild b S u v) R i := by
      intro v hv
      set c := horizChild b S u v
      set R' := A.erase v
      have hc : c.card ≤ L := le_trans (Finset.card_insert_le (horizArc b u v) S) hS
      have hbase := hih u hu v hv
      have hexpand :
          ∑ i ∈ R', (a * vertGap m b c i + boundary m b c R' i) =
            (∑ i ∈ R', a * vertGap m b c i) +
              (∑ i ∈ R', boundary m b c R i) +
              (∑ i ∈ R', horiz m b c i u) + ∑ i ∈ R', horiz m b c i v := by
        rw [Finset.sum_congr rfl fun i _ => by rw [boundary_erase_erase m b c hu hv i]]
        simp only [Finset.sum_add_distrib]
        ring
      have hvnot : v ∉ R' := Finset.not_mem_erase v A
      have hunot : u ∉ R' := fun hmem => Finset.not_mem_erase u R (Finset.mem_of_mem_erase hmem)
      have hfull_uv : horiz m b c u v = m c := by
        dsimp only [c, horiz, horizChild]
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self (horizArc b u v) S)]
      have hF_c := hfeas c [] (by simpa using hc)
      have hfull_vu : horiz m b c v u = m c :=
        (hF_c.symm (v, b) (u, b)).trans hfull_uv
      have hsum_u : ∑ i ∈ R', horiz m b c i u ≤ vertGap m b c u :=
        sum_horiz_le_vertGap m L b hfeas hc hvnot hfull_uv
      have hsum_v : ∑ i ∈ R', horiz m b c i v ≤ vertGap m b c v :=
        sum_horiz_le_vertGap m L b hfeas hc hunot hfull_vu
      linarith
    have hsum_children :
        ∑ v ∈ A, m (horizChild b S u v) ≤
          (∑ v ∈ A, vertGap m b (horizChild b S u v) u) +
            (∑ i ∈ A, (vertGap m b (horizChild b S u i) i +
              a * ∑ v ∈ A.erase i, vertGap m b (horizChild b S u v) i)) +
            ∑ i ∈ A, ∑ v ∈ A.erase i, boundary m b (horizChild b S u v) R i := by
      have h1 := Finset.sum_le_sum fun v hv => hchild v hv
      simp only [Finset.sum_add_distrib] at h1
      have hswap_vg :
          ∑ v ∈ A, ∑ i ∈ A.erase v, a * vertGap m b (horizChild b S u v) i =
            ∑ i ∈ A, a * ∑ v ∈ A.erase i, vertGap m b (horizChild b S u v) i := by
        rw [sum_offdiag_swap A (fun v i => a * vertGap m b (horizChild b S u v) i)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      have hswap_bnd :
          ∑ v ∈ A, ∑ i ∈ A.erase v, boundary m b (horizChild b S u v) R i =
            ∑ i ∈ A, ∑ v ∈ A.erase i, boundary m b (horizChild b S u v) R i :=
        sum_offdiag_swap A (fun v i => boundary m b (horizChild b S u v) R i)
      rw [hswap_vg, hswap_bnd] at h1
      simp only [Finset.sum_add_distrib]
      linarith
    have hvg_part :
        ∑ i ∈ A, (vertGap m b (horizChild b S u i) i +
            a * ∑ v ∈ A.erase i, vertGap m b (horizChild b S u v) i) =
          a * (∑ i ∈ A, vertGap m b S i) +
            a * (∑ i ∈ A, pairVertGap m b S u i) -
            a * (∑ i ∈ A, boundaryVertGap m b S R u i) -
            (a - 1) * (∑ i ∈ A, vertGap m b (horizChild b S u i) i) := by
      have hterm : ∀ i ∈ A,
          vertGap m b (horizChild b S u i) i +
              a * ∑ v ∈ A.erase i, vertGap m b (horizChild b S u v) i =
            a * vertGap m b S i + a * pairVertGap m b S u i -
              a * boundaryVertGap m b S R u i -
              (a - 1) * vertGap m b (horizChild b S u i) i := by
        intro i hi
        have herase :
            vertGap m b (horizChild b S u i) i +
                ∑ v ∈ A.erase i, vertGap m b (horizChild b S u v) i =
              ∑ v ∈ A, vertGap m b (horizChild b S u v) i :=
          Finset.add_sum_erase A (fun v => vertGap m b (horizChild b S u v) i) hi
        have heq := sum_horizChild_vertGap_eq m L b hfeas hS hu i
        have hmul :
            a * (∑ v ∈ A, vertGap m b (horizChild b S u v) i) =
              a * (vertGap m b S i + pairVertGap m b S u i - boundaryVertGap m b S R u i) :=
          congrArg (fun t => a * t) heq
        have hexp :
            a * (∑ v ∈ A, vertGap m b (horizChild b S u v) i) =
              a * vertGap m b (horizChild b S u i) i +
                a * ∑ v ∈ A.erase i, vertGap m b (horizChild b S u v) i := by
          rw [← herase, mul_add]
        linarith
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hbnd_part :
        ∑ i ∈ A, ∑ v ∈ A.erase i, boundary m b (horizChild b S u v) R i ≤
          (∑ i ∈ A, boundary m b S R i) + ∑ i ∈ A, boundaryVertGap m b S R i u := by
      have hterm : ∀ i ∈ A,
          ∑ v ∈ A.erase i, boundary m b (horizChild b S u v) R i ≤
            boundary m b S R i + boundaryVertGap m b S R i u := fun i _ =>
        sum_horizChild_boundary_le m L b hfeas hS R u (A.erase i) i
      simpa [Finset.sum_add_distrib] using Finset.sum_le_sum hterm
    have hsplit := mass_add_vertGap_eq m L b hfeas (S := S) (by omega) hu
    have hsumR_bnd :
        boundary m b S R u + ∑ i ∈ A, boundary m b S R i = ∑ i ∈ R, boundary m b S R i :=
      Finset.add_sum_erase R (fun i => boundary m b S R i) hu
    linarith
  have havg := Finset.sum_le_sum hpivot
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at havg
  have hcardR : (R.card : ℝ) = 2 * (k : ℝ) + 3 := by
    rw [hcard]
    push_cast
    ring
  have hsum_mass : ∑ _u ∈ R, m S = (2 * (k : ℝ) + 3) * m S := by
    rw [Finset.sum_const, nsmul_eq_mul, hcardR]
  have hsum_bnd :
      ∑ _u ∈ R, ∑ i ∈ R, boundary m b S R i =
        (2 * (k : ℝ) + 3) * ∑ i ∈ R, boundary m b S R i := by
    rw [Finset.sum_const, nsmul_eq_mul, hcardR]
  have hpart_vg :
      ∑ u ∈ R, ∑ i ∈ R.erase u, vertGap m b S i =
        (2 * (k : ℝ) + 2) * ∑ u ∈ R, vertGap m b S u := by
    rw [sum_offdiag_swap R (fun _ i => vertGap m b S i)]
    have hinner : ∀ u ∈ R,
        ∑ _i ∈ R.erase u, vertGap m b S u = (2 * (k : ℝ) + 2) * vertGap m b S u := by
      intro u hu
      have hcer : ((R.erase u).card : ℝ) = 2 * (k : ℝ) + 2 := by
        rw [Finset.card_erase_of_mem hu]
        have hnat : R.card - 1 = 2 * k + 2 := by omega
        rw [hnat]
        push_cast
        ring
      rw [Finset.sum_const, nsmul_eq_mul, hcer]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hsum_self_symm :
      ∑ u ∈ R, ∑ i ∈ R.erase u, vertGap m b (horizChild b S u i) i =
        ∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u := by
    rw [sum_offdiag_swap R (fun u i => vertGap m b (horizChild b S u i) i)]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact vertGap_horizChild_symm m L b hfeas hS v u
  have hsum_self_nonneg :
      0 ≤ ∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u := by
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
    have hFu := hfeas S [vertArc b u] (by simpa using hS)
    simpa [eval, vertGap, horizChild, horizArc] using hFu.nonneg_x (u, b) (v, b)
  have hsum_self_le :
      ∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u ≤
        2 * ∑ u ∈ R, vertGap m b S u := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => sum_horizChild_vertGap_self_le m L b hfeas hS (R.erase u) u
  have hsum_vg_nonneg : 0 ≤ ∑ i ∈ R, vertGap m b S i := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hF := hfeas S [] (by simp; omega)
    exact sub_nonneg.mpr (hF.le_q (i, b) (i, !b))
  have hself_term :
      (2 - a) * (∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u) ≤
        (a + 1) * ∑ u ∈ R, vertGap m b S u := by
    by_cases ha2 : a ≤ 2
    · have h1 : (2 - a) * (∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u) ≤
          (2 - a) * (2 * ∑ u ∈ R, vertGap m b S u) :=
        mul_le_mul_of_nonneg_left hsum_self_le (sub_nonneg.mpr ha2)
      nlinarith
    · have h1 : (2 - a) * (∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum_self_nonneg
      nlinarith
  have hsum_bvg_swap :
      ∑ u ∈ R, ∑ i ∈ R.erase u, boundaryVertGap m b S R i u =
        ∑ u ∈ R, ∑ i ∈ R.erase u, boundaryVertGap m b S R u i :=
    sum_offdiag_swap R (fun u i => boundaryVertGap m b S R i u)
  have hsum_bvg_nonneg :
      0 ≤ ∑ u ∈ R, ∑ i ∈ R.erase u, boundaryVertGap m b S R u i :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun i _ =>
      boundaryVertGap_nonneg m L b hfeas hS R u i
  have hbvg_cancel :
      (∑ u ∈ R, ∑ i ∈ R.erase u, boundaryVertGap m b S R i u) -
          a * (∑ u ∈ R, ∑ i ∈ R.erase u, boundaryVertGap m b S R u i) ≤ 0 := by
    rw [hsum_bvg_swap]
    nlinarith
  rw [hsum_mass, hsum_bnd, hpart_vg, hsum_self_symm] at havg
  have hcomb :
      (2 * (k : ℝ) + 3) * m S ≤
        (2 * (k : ℝ) + 3) * (a * (∑ i ∈ R, vertGap m b S i) + ∑ i ∈ R, boundary m b S R i) +
          a * ∑ u ∈ R, ∑ i ∈ R.erase u, pairVertGap m b S u i := by
    nlinarith
  have hden : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
  have hden_ne : (2 * (k : ℝ) + 3) ≠ 0 := ne_of_gt hden
  have hdiv :
      m S ≤
        (a * (∑ i ∈ R, vertGap m b S i) + ∑ i ∈ R, boundary m b S R i) +
          (a / (2 * (k : ℝ) + 3)) * ∑ u ∈ R, ∑ i ∈ R.erase u, pairVertGap m b S u i := by
    rw [← mul_le_mul_left hden]
    calc (2 * (k : ℝ) + 3) * m S
        ≤ (2 * (k : ℝ) + 3) * (a * (∑ i ∈ R, vertGap m b S i) + ∑ i ∈ R, boundary m b S R i) +
            a * ∑ u ∈ R, ∑ i ∈ R.erase u, pairVertGap m b S u i := hcomb
      _ = (2 * (k : ℝ) + 3) *
            ((a * (∑ i ∈ R, vertGap m b S i) + ∑ i ∈ R, boundary m b S R i) +
              (a / (2 * (k : ℝ) + 3)) * ∑ u ∈ R, ∑ i ∈ R.erase u, pairVertGap m b S u i) := by
          field_simp [hden_ne]
          ring
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hdiv

private theorem step_vert_cancel
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (a : ℝ) (ha1 : 1 ≤ a) (k : ℕ)
    {R : Finset I} {S : Finset (P I × P I)}
    (hS : S.card + 3 ≤ L) (hcard : R.card = 2 * k + 5)
    (hih : ∀ u ∈ R, ∀ v ∈ R.erase u,
      m (child b S u v) ≤
        (∑ i ∈ (R.erase u).erase v,
          (a * vertGap m b (child b S u v) i +
            boundary m b (child b S u v) ((R.erase u).erase v) i)) +
          (a / (2 * (k : ℝ) + 3)) *
            ∑ i ∈ (R.erase u).erase v,
              ∑ j ∈ ((R.erase u).erase v).erase i,
                pairVertGap m b (child b S u v) i j) :
    m S ≤ ∑ i ∈ R, (a * vertGap m b S i + boundary m b S R i) := by
  have ha0 : (0 : ℝ) ≤ a := le_trans zero_le_one ha1
  have hden : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
  have hden_ne : (2 * (k : ℝ) + 3) ≠ 0 := ne_of_gt hden
  have hcoeff0 : (0 : ℝ) ≤ a / (2 * (k : ℝ) + 3) := div_nonneg ha0 (le_of_lt hden)
  have hpivot : ∀ u ∈ R,
      m S ≤
        (∑ i ∈ R, (a * vertGap m b S i + boundary m b S R i)) -
          a * (∑ i ∈ R.erase u, pairVertGap m b S u i) +
          (a / (2 * (k : ℝ) + 3)) *
            ∑ i ∈ R.erase u, ∑ j ∈ (R.erase u).erase i, pairVertGap m b S i j := by
    intro u hu
    set A : Finset I := R.erase u
    have hchild : ∀ v ∈ A,
        m (child b S u v) ≤
          (∑ i ∈ A, a * vertGap m b (child b S u v) i) +
            (∑ i ∈ A.erase v, boundary m b (child b S u v) R i) +
            (a / (2 * (k : ℝ) + 3)) *
              ∑ i ∈ A.erase v, ∑ j ∈ (A.erase v).erase i,
                pairVertGap m b (child b S u v) i j := by
      intro v hv
      set c := child b S u v
      set R' := A.erase v
      have hc : c.card ≤ L := by
        have h1 := Finset.card_insert_le (horizArc b u v) (insert (vertArc b u) S)
        have h2 := Finset.card_insert_le (vertArc b u) S
        dsimp only [c, child]
        omega
      have hbase := hih u hu v hv
      have hexpand :
          ∑ i ∈ R', (a * vertGap m b c i + boundary m b c R' i) =
            (∑ i ∈ R', a * vertGap m b c i) +
              (∑ i ∈ R', boundary m b c R i) +
              (∑ i ∈ R', horiz m b c i u) + ∑ i ∈ R', horiz m b c i v := by
        rw [Finset.sum_congr rfl fun i _ => by rw [boundary_erase_erase m b c hu hv i]]
        simp only [Finset.sum_add_distrib]
        ring
      have hvnot : v ∉ R' := Finset.not_mem_erase v A
      have hunot : u ∉ R' := fun hmem => Finset.not_mem_erase u R (Finset.mem_of_mem_erase hmem)
      have hfull_uv : horiz m b c u v = m c := by
        dsimp only [c, horiz, child]
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self (horizArc b u v) _)]
      have hF_c := hfeas c [] (by simpa using hc)
      have hfull_vu : horiz m b c v u = m c :=
        (hF_c.symm (v, b) (u, b)).trans hfull_uv
      have hvg_u : vertGap m b c u = 0 := by
        have hmem : vertArc b u ∈ c :=
          Finset.mem_insert_of_mem (Finset.mem_insert_self (vertArc b u) S)
        rw [vertGap, Finset.insert_eq_of_mem hmem, sub_self]
      have hsum_u : ∑ i ∈ R', horiz m b c i u ≤ 0 := by
        calc ∑ i ∈ R', horiz m b c i u
            ≤ vertGap m b c u := sum_horiz_le_vertGap m L b hfeas hc hvnot hfull_uv
          _ = 0 := hvg_u
      have hvg_v_nonneg : 0 ≤ vertGap m b c v :=
        sub_nonneg.mpr (hF_c.le_q (v, b) (v, !b))
      have hsum_v : ∑ i ∈ R', horiz m b c i v ≤ a * vertGap m b c v := by
        calc ∑ i ∈ R', horiz m b c i v
            ≤ vertGap m b c v := sum_horiz_le_vertGap m L b hfeas hc hunot hfull_vu
          _ ≤ a * vertGap m b c v := by nlinarith
      have herase_vg :
          a * vertGap m b c v + ∑ i ∈ R', a * vertGap m b c i = ∑ i ∈ A, a * vertGap m b c i :=
        Finset.add_sum_erase A (fun i => a * vertGap m b c i) hv
      linarith
    have hsum_children := Finset.sum_le_sum fun v hv => hchild v hv
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_children
    have hvg_sum :
        a * (∑ v ∈ A, ∑ i ∈ A, vertGap m b (child b S u v) i) ≤
          a * (∑ i ∈ A, vertGap m b S i) - a * (∑ i ∈ A, pairVertGap m b S u i) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ i ∈ A,
          a * (∑ v ∈ A, vertGap m b (child b S u v) i) ≤
            a * vertGap m b S i - a * pairVertGap m b S u i := by
        intro i _
        have hle := sum_child_vertGap_le_sub_pair m L b hfeas (S := S) (by omega) u A i
        have hmul := mul_le_mul_of_nonneg_left hle ha0
        linarith
      have h1 := Finset.sum_le_sum hterm
      simpa [Finset.sum_sub_distrib, ← Finset.mul_sum] using h1
    have hbnd_sum :
        ∑ v ∈ A, ∑ i ∈ A.erase v, boundary m b (child b S u v) R i ≤
          ∑ i ∈ A, boundary m b S R i := by
      rw [sum_offdiag_swap A (fun v i => boundary m b (child b S u v) R i)]
      exact Finset.sum_le_sum fun i _ =>
        sum_child_boundary_le m L b hfeas (S := S) (by omega) R u (A.erase i) i
    have hpair_sum :
        ∑ v ∈ A, ∑ i ∈ A.erase v, ∑ j ∈ (A.erase v).erase i,
            pairVertGap m b (child b S u v) i j ≤
          ∑ i ∈ A, ∑ j ∈ A.erase i, pairVertGap m b S i j := by
      rw [sum_triple_erase_swap A (fun v i j => pairVertGap m b (child b S u v) i j)]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        sum_child_pairVertGap_le m L b hfeas hS u ((A.erase i).erase j) i j
    have hpair_mul := mul_le_mul_of_nonneg_left hpair_sum hcoeff0
    have hsplit := mass_le_split_vert m L b hfeas (S := S) (by omega) hu
    have hvg_u_le : vertGap m b S u ≤ a * vertGap m b S u := by
      have hF := hfeas S [] (by simp; omega)
      have h0 : 0 ≤ vertGap m b S u := sub_nonneg.mpr (hF.le_q (u, b) (u, !b))
      nlinarith
    have hsumR_vg :
        a * vertGap m b S u + a * ∑ i ∈ A, vertGap m b S i =
          ∑ i ∈ R, a * vertGap m b S i := by
      rw [← Finset.mul_sum, ← mul_add]
      exact congrArg (fun t => a * t) (Finset.add_sum_erase R (fun i => vertGap m b S i) hu)
    have hsumR_bnd :
        boundary m b S R u + ∑ i ∈ A, boundary m b S R i = ∑ i ∈ R, boundary m b S R i :=
      Finset.add_sum_erase R (fun i => boundary m b S R i) hu
    simp only [Finset.sum_add_distrib]
    linarith
  have havg := Finset.sum_le_sum hpivot
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at havg
  have hcardR : (R.card : ℝ) = 2 * (k : ℝ) + 5 := by
    rw [hcard]
    push_cast
    ring
  have hsum_mass : ∑ _u ∈ R, m S = (2 * (k : ℝ) + 5) * m S := by
    rw [Finset.sum_const, nsmul_eq_mul, hcardR]
  have hsum_vgR :
      ∑ _u ∈ R, ∑ i ∈ R, vertGap m b S i =
        (2 * (k : ℝ) + 5) * ∑ i ∈ R, vertGap m b S i := by
    rw [Finset.sum_const, nsmul_eq_mul, hcardR]
  have hsum_bndR :
      ∑ _u ∈ R, ∑ i ∈ R, boundary m b S R i =
        (2 * (k : ℝ) + 5) * ∑ i ∈ R, boundary m b S R i := by
    rw [Finset.sum_const, nsmul_eq_mul, hcardR]
  have htriple :
      ∑ u ∈ R, ∑ i ∈ R.erase u, ∑ j ∈ (R.erase u).erase i, pairVertGap m b S i j =
        (2 * (k : ℝ) + 3) * ∑ i ∈ R, ∑ j ∈ R.erase i, pairVertGap m b S i j := by
    rw [sum_triple_erase_const R (fun i j => pairVertGap m b S i j)]
    have hsub : ((R.card - 2 : ℕ) : ℝ) = 2 * (k : ℝ) + 3 := by
      have hnat : R.card - 2 = 2 * k + 3 := by omega
      rw [hnat]
      push_cast
      ring
    rw [hsub]
  have hcancel :
      (a / (2 * (k : ℝ) + 3)) *
          ((2 * (k : ℝ) + 3) * ∑ i ∈ R, ∑ j ∈ R.erase i, pairVertGap m b S i j) =
        a * ∑ u ∈ R, ∑ i ∈ R.erase u, pairVertGap m b S u i := by
    field_simp [hden_ne]
    ring
  rw [hsum_mass, hsum_vgR, hsum_bndR, htriple, hcancel] at havg
  have hpos : (0 : ℝ) < 2 * (k : ℝ) + 5 := by positivity
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact le_of_mul_le_mul_left (by linarith) hpos

private theorem step_two_jump
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (a : ℝ) (ha1 : 1 ≤ a) (k : ℕ)
    {R : Finset I} {S : Finset (P I × P I)}
    (hS : S.card + 3 ≤ L) (hcard : R.card = 2 * k + 5)
    (hih : ∀ (R'' : Finset I) (c' : Finset (P I × P I)),
      c'.card ≤ S.card + 3 → R''.card = 2 * k + 1 →
      m c' ≤ ∑ i ∈ R'', (a * vertGap m b c' i + boundary m b c' R'' i)) :
    m S ≤ ∑ i ∈ R, (a * vertGap m b S i + boundary m b S R i) := by
  refine step_vert_cancel m L b hfeas a ha1 k hS hcard ?_
  intro u hu v hv
  set c := child b S u v
  set R' := (R.erase u).erase v
  have hc_le : c.card ≤ S.card + 2 := by
    have h1 := Finset.card_insert_le (horizArc b u v) (insert (vertArc b u) S)
    have h2 := Finset.card_insert_le (vertArc b u) S
    dsimp only [c, child]
    omega
  have hR'card : R'.card = 2 * k + 3 := by
    rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu, hcard]
    omega
  refine step_horiz_pair m L b hfeas a ha1 k (by omega) hR'card ?_
  intro u' hu' v' hv'
  have hc'_le : (horizChild b c u' v').card ≤ S.card + 3 := by
    have h1 := Finset.card_insert_le (horizArc b u' v') c
    dsimp only [horizChild]
    omega
  have hR''card : ((R'.erase u').erase v').card = 2 * k + 1 := by
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu', hR'card]
    omega
  exact hih ((R'.erase u').erase v') (horizChild b c u' v') hc'_le hR''card

end Helpers

section Main

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Two-step induction lifts a base bound from odd size `2 * k₀ + 1` to `2 * (k₀ + 2 * s) + 1`. -/
theorem mass_le_sum_paired
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (a : ℝ) (ha1 : 1 ≤ a) (k₀ s : ℕ)
    (hbase : ∀ (R₀ : Finset I) (S₀ : Finset (P I × P I)),
      S₀.card + k₀ ≤ L → R₀.card = 2 * k₀ + 1 →
      m S₀ ≤ ∑ i ∈ R₀, (a * vertGap m b S₀ i + boundary m b S₀ R₀ i))
    (R : Finset I) (S : Finset (P I × P I))
    (hS : S.card + (k₀ + 3 * s) ≤ L) (hcard : R.card = 2 * (k₀ + 2 * s) + 1) :
    m S ≤ ∑ i ∈ R, (a * vertGap m b S i + boundary m b S R i) := by
  induction s generalizing R S with
  | zero =>
    exact hbase R S (by simpa using hS) (by simpa using hcard)
  | succ s ih =>
    refine step_two_jump m L b hfeas a ha1 (k₀ + 2 * s) (by omega) (by omega) ?_
    intro R'' c' hc' hR''
    exact ih R'' c' (by omega) hR''

/-- At signed budget `d + s` with `2 * s ≤ d`, the prism obeys the reduced-depth deficiency bound. -/
theorem tradeoff_defect_ge_one
    (m : Finset (P I × P I) → ℝ) (d s : ℕ) (hs : 2 * s ≤ d)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d + s →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (1 : ℝ) ≤
      max 1 (priceCoeff (d - 2 * s)) * vertGapSum (baseProj m) + diagSum (baseProj m) := by
  set k₀ : ℕ := d - 2 * s
  set a : ℝ := max 1 (priceCoeff k₀)
  have ha1 : (1 : ℝ) ≤ a := le_max_left _ _
  have hbase : ∀ (R₀ : Finset I) (S₀ : Finset (P I × P I)),
      S₀.card + k₀ ≤ d + s → R₀.card = 2 * k₀ + 1 →
      m S₀ ≤ ∑ i ∈ R₀, (a * vertGap m true S₀ i + boundary m true S₀ R₀ i) := by
    intro R₀ S₀ hS₀ hR₀
    have hsharp := mass_le_sum_sharp m (d + s) true hfeas k₀ R₀ S₀ hS₀ hR₀
    have hle :
        ∑ i ∈ R₀, (priceCoeff k₀ * vertGap m true S₀ i + boundary m true S₀ R₀ i) ≤
          ∑ i ∈ R₀, (a * vertGap m true S₀ i + boundary m true S₀ R₀ i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hF := hfeas S₀ [] (by simp; omega)
      have hvg : 0 ≤ vertGap m true S₀ i := sub_nonneg.mpr (hF.le_q (i, true) (i, false))
      have hmul := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (priceCoeff k₀)) hvg
      linarith
    exact le_trans hsharp hle
  have hmain := mass_le_sum_paired m (d + s) true hfeas a ha1 k₀ s hbase Finset.univ ∅
    (by simp [k₀]; omega) (by simpa [Finset.card_univ, k₀] using (show Fintype.card I = 2 * (k₀ + 2 * s) + 1 by omega))
  simpa [hm0, vertGap, boundary, diag, vertArc, diagArc, vertGapSum, diagSum, baseProj,
    Finset.sum_add_distrib, ← Finset.mul_sum] using hmain

/-- For `2 * s < d` at signed budget `d + s`, the vertical-gap coefficient is `2 ^ (d - 2 * s - 1)` or less. -/
theorem tradeoff_defect_two_pow_ge_one
    (m : Finset (P I × P I) → ℝ) (d s : ℕ) (hs : 2 * s < d)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d + s →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (1 : ℝ) ≤ (2 : ℝ) ^ (d - 2 * s - 1) * vertGapSum (baseProj m) + diagSum (baseProj m) := by
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have h1 := tradeoff_defect_ge_one m d s (Nat.le_of_lt hs) hcard hm0 hfeas
  have hge1 : (1 : ℝ) ≤ priceCoeff (d - 2 * s) := priceCoeff_ge_one (by omega)
  have hmax : max (1 : ℝ) (priceCoeff (d - 2 * s)) = priceCoeff (d - 2 * s) := max_eq_right hge1
  have hpow : priceCoeff (d - 2 * s) ≤ (2 : ℝ) ^ (d - 2 * s - 1) :=
    priceCoeff_le_two_pow (by omega)
  rw [hmax] at h1
  have h2 := mul_le_mul_of_nonneg_right hpow hA
  linarith

/-- At signed budget `combBudget d = d + d / 2`, the unit-weight deficiency sum is `1` or more. -/
theorem defect_ge_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ combBudget d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (1 : ℝ) ≤ vertGapSum (baseProj m) + diagSum (baseProj m) := by
  have hs : 2 * (d / 2) ≤ d := by omega
  have h1 := tradeoff_defect_ge_one m d (d / 2) hs hcard hm0 (by simpa [combBudget] using hfeas)
  have hrem : d - 2 * (d / 2) ≤ 1 := by omega
  have hcoeff : max (1 : ℝ) (priceCoeff (d - 2 * (d / 2))) = 1 := by
    interval_cases (d - 2 * (d / 2))
    · rw [priceCoeff_zero]
      exact max_eq_left zero_le_one
    · rw [priceCoeff_one]
      exact max_self (1 : ℝ)
  simpa [hcoeff] using h1

/-- At signed budget `unpricedBudget d = d + (d - 1) / 2`, `(9 / 5) * vertGapSum + diagSum` is `1` or more. -/
theorem unpriced_defect_nine_fifths_ge_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ unpricedBudget d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (1 : ℝ) ≤ (9 / 5 : ℝ) * vertGapSum (baseProj m) + diagSum (baseProj m) := by
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have hs : 2 * ((d - 1) / 2) ≤ d := by omega
  have h1 := tradeoff_defect_ge_one m d ((d - 1) / 2) hs hcard hm0
    (by simpa [unpricedBudget] using hfeas)
  have hrem : d - 2 * ((d - 1) / 2) ≤ 2 := by omega
  have hcoeff : max (1 : ℝ) (priceCoeff (d - 2 * ((d - 1) / 2))) ≤ 9 / 5 := by
    interval_cases (d - 2 * ((d - 1) / 2))
    · rw [priceCoeff_zero]; norm_num
    · rw [priceCoeff_one]; norm_num
    · rw [priceCoeff_two]; norm_num
  have h2 := mul_le_mul_of_nonneg_right hcoeff hA
  linarith

/-- At signed budget `unpricedBudget d = d + (d - 1) / 2`, `2 * vertGapSum + diagSum` is `1` or more. -/
theorem unpriced_defect_ge_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ unpricedBudget d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (1 : ℝ) ≤ 2 * vertGapSum (baseProj m) + diagSum (baseProj m) := by
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have h1 := unpriced_defect_nine_fifths_ge_one m d hcard hm0 hfeas
  linarith

/-- At signed budget `combBudget d`, each cost pair with `2 * α ≤ β` obeys the cost bound. -/
theorem cost_ge
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (α β : ℝ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ combBudget d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hα : 0 ≤ α) (hαβ : 2 * α ≤ β) :
    (α + β) * (Fintype.card I : ℝ) + α ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else α) + (if u.1 = v.1 then 0 else β)) * baseProj m u v := by
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hdef := defect_ge_one m d hcard hm0 hfeas
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have hα_mul : α ≤ α * (vertGapSum (baseProj m) + diagSum (baseProj m)) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hdef hα
  have hgap : 0 ≤ (β - 2 * α) * vertGapSum (baseProj m) :=
    mul_nonneg (sub_nonneg.mpr hαβ) hA
  rw [PrismPrice.cost_eq α β (baseProj m) hx]
  linarith

/-- At signed budget `unpricedBudget d`, each cost pair with `(14 / 5) * α ≤ β` obeys the cost bound. -/
theorem cost_ge_unpriced
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (α β : ℝ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ unpricedBudget d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hα : 0 ≤ α) (hαβ : (14 / 5 : ℝ) * α ≤ β) :
    (α + β) * (Fintype.card I : ℝ) + α ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else α) + (if u.1 = v.1 then 0 else β)) * baseProj m u v := by
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hdef := unpriced_defect_nine_fifths_ge_one m d hcard hm0 hfeas
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have hα_mul : α ≤ α * ((9 / 5 : ℝ) * vertGapSum (baseProj m) + diagSum (baseProj m)) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hdef hα
  have hgap : 0 ≤ (β - (14 / 5 : ℝ) * α) * vertGapSum (baseProj m) :=
    mul_nonneg (sub_nonneg.mpr hαβ) hA
  rw [PrismPrice.cost_eq α β (baseProj m) hx]
  linarith

/-- For `α = 1` and `β = 3`, each signed lift of budget `d + (d - 1) / 2` has a cost of `4 * Fintype.card I + 1` or more. -/
theorem objective_ge
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ unpricedBudget d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    4 * (Fintype.card I : ℝ) + 1 ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} := by
  have hmain := cost_ge_unpriced m d 1 3 hcard hm0 hfeas zero_le_one (by norm_num)
  have h4 : (1 : ℝ) + 3 = 4 := by norm_num
  have hcongr :
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else (1 : ℝ)) + (if u.1 = v.1 then 0 else (3 : ℝ))) * baseProj m u v =
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} := by
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : u.1 = v.1 <;> simp [h1, baseProj]
  rw [h4, hcongr] at hmain
  exact hmain

/-- At signed budget `d + s` with `2 * s ≤ d`, each lift obeys the tradeoff cost bound. -/
theorem tradeoff_cost_ge
    (m : Finset (P I × P I) → ℝ) (d s : ℕ) (α β : ℝ) (hs : 2 * s ≤ d)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d + s →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hα : 0 ≤ α) (hαβ : (max 1 (priceCoeff (d - 2 * s)) + 1) * α ≤ β) :
    (α + β) * (Fintype.card I : ℝ) + α ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else α) + (if u.1 = v.1 then 0 else β)) * baseProj m u v := by
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hdef := tradeoff_defect_ge_one m d s hs hcard hm0 hfeas
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have hα_mul :
      α ≤ α * (max 1 (priceCoeff (d - 2 * s)) * vertGapSum (baseProj m) + diagSum (baseProj m)) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hdef hα
  have hgap : 0 ≤ (β - (max 1 (priceCoeff (d - 2 * s)) + 1) * α) * vertGapSum (baseProj m) :=
    mul_nonneg (sub_nonneg.mpr hαβ) hA
  rw [PrismPrice.cost_eq α β (baseProj m) hx]
  linarith

#print axioms mass_le_sum_paired
#print axioms tradeoff_defect_ge_one
#print axioms tradeoff_defect_two_pow_ge_one
#print axioms defect_ge_one
#print axioms unpriced_defect_nine_fifths_ge_one
#print axioms unpriced_defect_ge_one
#print axioms cost_ge
#print axioms cost_ge_unpriced
#print axioms objective_ge
#print axioms tradeoff_cost_ge

end Main

end PrismUnpriced
