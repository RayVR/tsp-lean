import QuartetFive
import QuartetRobust

namespace TourDecomposition.QuartetAdaptive
open Finset TreeBalance TourDecomposition.Quartet

/-- The radius equals one quarter of the cycle cost gap. -/
def ε : ℚ := (2 - 1) / 4

private theorem strictOn_singleton {V : Type*} [DecidableEq V]
    {c : V → V → ℚ} {S : Finset V} (a : V) : StrictOn c S {a} := by
  intro _ v _ y _ _ _ _ _ _ hv hy _ hvy
  exact False.elim (hvy ((mem_singleton.mp hv).trans (mem_singleton.mp hy).symm))

private theorem strictOn_pair_of_wins {V : Type*} [LinearOrder V]
    {c : V → V → ℚ} (hc : ∀ i j, c i j = c j i)
    {a b d e : V} (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (hw : Wins c a b d e) : StrictOn c {a,b,d,e} {a,b} := by
  intro u v x y hu hv hx hy huA hxA hvA hyA hux hvy
  have hout {z : V} (hz : z ∈ ({a,b,d,e} : Finset V)) (hzA : z ∉ ({a,b} : Finset V)) :
      z = d ∨ z = e := by
    simp only [mem_insert,mem_singleton] at hz hzA
    rcases hz with h | h | h | h
    · exact False.elim (hzA (Or.inl h))
    · exact False.elim (hzA (Or.inr h))
    · exact Or.inl h
    · exact Or.inr h
  have hin {z : V} (hz : z ∈ ({a,b} : Finset V)) : z = a ∨ z = b := by
    simpa only [mem_insert,mem_singleton] using hz
  obtain rfl | rfl := hout hu huA
  all_goals obtain rfl | rfl := hout hx hxA
  all_goals obtain rfl | rfl := hin hvA
  all_goals obtain rfl | rfl := hin hyA
  all_goals try contradiction
  all_goals unfold Wins at hw
  all_goals linarith [hw.1,hw.2,hc u v,hc u x,hc u y,hc v x,hc v y,hc x y]

private theorem good_four_of_wins {V : Type*} [LinearOrder V] [Fintype V]
    {c : V → V → ℚ} (hc : ∀ i j, c i j = c j i)
    {a b d e : V} (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (hw : Wins c a b d e) : Good c {a,b,d,e} := by
  let l : BinTree V := .node (.leaf a) (.leaf b)
  let r : BinTree V := .node (.leaf d) (.leaf e)
  let t : BinTree V := .node l r
  have hl : l.leaves = {a,b} := by ext z; simp [l,BinTree.leaves]
  have hr : r.leaves = {d,e} := by ext z; simp [r,BinTree.leaves]
  have ht : t.leaves = {a,b,d,e} := by
    ext z
    simp only [t,BinTree.leaves,hl,hr,mem_union,mem_insert,mem_singleton]
    tauto
  have hdis : t.DisjointSubtrees := by
    simp only [t,l,r,BinTree.DisjointSubtrees,BinTree.leaves,disjoint_left,mem_insert,
      mem_singleton]
    aesop
  have hw' : Wins c d e a b := by
    unfold Wins at hw ⊢
    rw [hc d a,hc e b,hc d b,hc e a]
    constructor <;> linarith [hw.1,hw.2]
  have hp₁ := strictOn_pair_of_wins hc hab had hae hbd hbe hde hw
  have hp₂ := strictOn_pair_of_wins hc hde had.symm hbd.symm hae.symm hbe.symm hab hw'
  have hsub : ∀ A ∈ t.subtrees, StrictOn c {a,b,d,e} A := by
    intro A hA
    simp only [t,BinTree.subtrees,mem_insert,mem_union] at hA
    rcases hA with hA | hA | hA
    · rw [hA,hl,hr]
      have heq : ({a,b} ∪ {d,e} : Finset V) = {a,b,d,e} := by
        ext z
        simp only [mem_union,mem_insert,mem_singleton]
        tauto
      rw [heq]
      exact strictOn_of_subset (Subset.refl _)
    · simp only [l,BinTree.subtrees,BinTree.leaves,mem_insert,mem_union,
        mem_singleton] at hA
      rcases hA with hA | hA | hA
      · rw [hA]
        simpa only [hl] using hp₁
      · rw [hA]
        exact strictOn_singleton a
      · rw [hA]
        exact strictOn_singleton b
    · simp only [r,BinTree.subtrees,BinTree.leaves,mem_insert,mem_union,
        mem_singleton] at hA
      rcases hA with hA | hA | hA
      · rw [hA]
        convert hp₂ using 1
        ext z
        simp only [mem_insert,mem_singleton]
        tauto
      · rw [hA]
        exact strictOn_singleton d
      · rw [hA]
        exact strictOn_singleton e
  exact good_of_tree hc (attachExceptions_disjoint t hdis) (attachExceptions_leaves t)
    (attachExceptions_strict_sides ht hc hsub)

private theorem bounds {c : Fin 5 → Fin 5 → ℚ}
    (hc : Within QuartetFive.q c univ ε) {i j : Fin 5} (hij : i ≠ j) :
    QuartetFive.q i j - ε ≤ c i j ∧ c i j ≤ QuartetFive.q i j + ε := by
  have h := hc i (mem_univ i) j (mem_univ j) hij
  rw [abs_le] at h
  constructor <;> linarith

private theorem adjacent_window_wins {c : Fin 5 → Fin 5 → ℚ}
    (hc : Within QuartetFive.q c univ ε) :
    Wins c 0 1 2 3 ∨ Wins c 1 2 3 4 := by
  have h01 := bounds hc (i := (0 : Fin 5)) (j := 1) (by decide)
  have h23 := bounds hc (i := (2 : Fin 5)) (j := 3) (by decide)
  have h02 := bounds hc (i := (0 : Fin 5)) (j := 2) (by decide)
  have h13 := bounds hc (i := (1 : Fin 5)) (j := 3) (by decide)
  have h03 := bounds hc (i := (0 : Fin 5)) (j := 3) (by decide)
  have h12 := bounds hc (i := (1 : Fin 5)) (j := 2) (by decide)
  have h34 := bounds hc (i := (3 : Fin 5)) (j := 4) (by decide)
  have h14 := bounds hc (i := (1 : Fin 5)) (j := 4) (by decide)
  have q01 : QuartetFive.q 0 1 = 1 := by decide
  have q23 : QuartetFive.q 2 3 = 1 := by decide
  have q02 : QuartetFive.q 0 2 = 2 := by decide
  have q13 : QuartetFive.q 1 3 = 2 := by decide
  have q03 : QuartetFive.q 0 3 = 2 := by decide
  have q12 : QuartetFive.q 1 2 = 1 := by decide
  have q34 : QuartetFive.q 3 4 = 1 := by decide
  have q14 : QuartetFive.q 1 4 = 2 := by decide
  rw [q01] at h01
  rw [q23] at h23
  rw [q02] at h02
  rw [q13] at h13
  rw [q03] at h03
  rw [q12] at h12
  rw [q34] at h34
  rw [q14] at h14
  norm_num [ε] at h01 h23 h02 h13 h03 h12 h34 h14
  have hfar0 : c 0 1 + c 2 3 < c 0 2 + c 1 3 := by linarith
  have hfar1 : c 1 2 + c 3 4 < c 1 3 + c 2 4 := by
    have h24 := bounds hc (i := (2 : Fin 5)) (j := 4) (by decide)
    have q24 : QuartetFive.q 2 4 = 2 := by decide
    rw [q24] at h24
    norm_num [ε] at h24
    linarith
  by_cases hrun0 : c 0 1 + c 2 3 < c 0 3 + c 1 2
  · exact Or.inl ⟨hfar0,hrun0⟩
  by_cases hrun1 : c 1 2 + c 3 4 < c 1 4 + c 2 3
  · exact Or.inr ⟨hfar1,hrun1⟩
  have hrun0' := le_of_not_gt hrun0
  have hrun1' := le_of_not_gt hrun1
  exfalso
  linarith

/-- Each perturbation at this radius needs at most one adaptive exception. -/
theorem adaptive_exceptions_le_one {c : Fin 5 → Fin 5 → ℚ}
    (hs : ∀ i j, c i j = c j i) (hc : Within QuartetFive.q c univ ε) :
    (exceptions c).card ≤ 1 := by
  rcases adjacent_window_wins hc with hw | hw
  · apply ((exceptions_spec c).2 {4} ?_).trans_eq (card_singleton 4)
    have h := good_four_of_wins hs (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hw
    refine @Good.subset (Fin 5) (fun a b => LinearOrder.toDecidableEq a b)
      c {0,1,2,3} {4}ᶜ h ?_
    intro x hx
    fin_cases x <;> simp_all
  · apply ((exceptions_spec c).2 {0} ?_).trans_eq (card_singleton 0)
    have h := good_four_of_wins hs (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hw
    refine @Good.subset (Fin 5) (fun a b => LinearOrder.toDecidableEq a b)
      c {1,2,3,4} {0}ᶜ h ?_
    intro x hx
    fin_cases x <;> simp_all

private theorem not_margin_compl_singleton (v : Fin 5) :
    ¬ QuartetMargin QuartetFive.q ({v}ᶜ : Finset (Fin 5)) ε := by
  fin_cases v
  all_goals intro hm
  · have h := hm 1 (by simp) 2 (by simp) 3 (by simp) 4 (by simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel)
    have heq : QuartetFive.q 1 2 + QuartetFive.q 3 4 + 4 * ε =
        QuartetFive.q 1 4 + QuartetFive.q 2 3 := by decide +kernel
    exact (not_lt_of_ge heq.ge) h.2
  · have h := hm 2 (by simp) 3 (by simp) 4 (by simp) 0 (by simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel)
    have heq : QuartetFive.q 2 3 + QuartetFive.q 4 0 + 4 * ε =
        QuartetFive.q 2 0 + QuartetFive.q 3 4 := by decide +kernel
    exact (not_lt_of_ge heq.ge) h.2
  · have h := hm 3 (by simp) 4 (by simp) 0 (by simp) 1 (by simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel)
    have heq : QuartetFive.q 3 4 + QuartetFive.q 0 1 + 4 * ε =
        QuartetFive.q 3 1 + QuartetFive.q 4 0 := by decide +kernel
    exact (not_lt_of_ge heq.ge) h.2
  · have h := hm 4 (by simp) 0 (by simp) 1 (by simp) 2 (by simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel)
    have heq : QuartetFive.q 4 0 + QuartetFive.q 1 2 + 4 * ε =
        QuartetFive.q 4 2 + QuartetFive.q 0 1 := by decide +kernel
    exact (not_lt_of_ge heq.ge) h.2
  · have h := hm 0 (by simp) 1 (by simp) 2 (by simp) 3 (by simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel)
    have heq : QuartetFive.q 0 1 + QuartetFive.q 2 3 + 4 * ε =
        QuartetFive.q 0 3 + QuartetFive.q 1 2 := by decide +kernel
    exact (not_lt_of_ge heq.ge) h.2

/-- Each fixed deletion of at most one city fails the margin test. -/
theorem no_fixed_one_exception (D : Finset (Fin 5)) (hD : D.card ≤ 1) :
    ¬ (Good QuartetFive.q Dᶜ ∧ QuartetMargin QuartetFive.q Dᶜ ε) := by
  intro h
  by_cases hne : D.Nonempty
  · obtain ⟨v,hv⟩ := hne
    have hsingle : D = {v} := by
      ext x
      constructor
      · intro hx
        exact mem_singleton.mpr (card_le_one.mp hD x hx v hv)
      · intro hx
        exact (mem_singleton.mp hx) ▸ hv
    rw [hsingle] at h
    exact not_margin_compl_singleton v h.2
  · rw [not_nonempty_iff_eq_empty.mp hne] at h
    exact QuartetFive.not_good_univ (by simpa using h.1)

/-- The five-cycle requires one more exception if the set is fixed. -/
theorem adaptive_fixed_gap :
    (∀ c : Fin 5 → Fin 5 → ℚ, (∀ i j, c i j = c j i) →
      Within QuartetFive.q c univ ε → (exceptions c).card ≤ 1) ∧
    (∀ D : Finset (Fin 5), D.card ≤ 1 →
      ¬ (Good QuartetFive.q Dᶜ ∧ QuartetMargin QuartetFive.q Dᶜ ε)) := by
  exact ⟨fun _ => adaptive_exceptions_le_one,no_fixed_one_exception⟩

/-- The minimum fixed robust exception set has two cities. -/
theorem robust_exceptions_eq_two :
    (robustExceptions QuartetFive.q ε).card = 2 := by
  have hdec : instDecidableEqFin 5 =
      (fun a b => LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  have hfeas : Good QuartetFive.q ({0,1}ᶜ : Finset (Fin 5)) ∧
      QuartetMargin QuartetFive.q ({0,1}ᶜ : Finset (Fin 5)) ε := by
    decide +kernel
  rw [hdec] at hfeas
  have hu : (robustExceptions QuartetFive.q ε).card ≤ 2 := by
    exact ((robust_spec QuartetFive.q ε).2 {0,1} hfeas).trans_eq (by decide)
  have hl : 2 ≤ (robustExceptions QuartetFive.q ε).card := by
    by_contra hnot
    have hlt : (robustExceptions QuartetFive.q ε).card < 2 := lt_of_not_ge hnot
    have hcard : (robustExceptions QuartetFive.q ε).card ≤ 1 := by omega
    have hgood := (robust_spec QuartetFive.q ε).1
    rw [← hdec] at hgood
    exact no_fixed_one_exception (robustExceptions QuartetFive.q ε) hcard
      hgood
  omega

/-- The maximum adaptive exception count is one at this radius. -/
theorem adaptive_maximum_one :
    (∀ c : Fin 5 → Fin 5 → ℚ, (∀ i j, c i j = c j i) →
      Within QuartetFive.q c univ ε → (exceptions c).card ≤ 1) ∧
    ∃ c : Fin 5 → Fin 5 → ℚ, (∀ i j, c i j = c j i) ∧
      Within QuartetFive.q c univ ε ∧ (exceptions c).card = 1 := by
  refine ⟨fun _ => adaptive_exceptions_le_one,
    ⟨QuartetFive.q,QuartetFive.q_symm,?_,QuartetFive.defect_one⟩⟩
  intro i _ j _ _
  norm_num [ε]

#print axioms adaptive_exceptions_le_one
#print axioms no_fixed_one_exception
#print axioms adaptive_fixed_gap
#print axioms robust_exceptions_eq_two
#print axioms adaptive_maximum_one

end TourDecomposition.QuartetAdaptive
