import TripleMetric
import TourPermutation

/-!
# Tour extraction from the triple-city metric

A tour with a small number of cost-two edges gives a large directed cycle relation.
-/

namespace TripleMetric

open Finset TSPRealTours SelectedCutTours TourDecomposition

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private def first (u : V) : City V := (u, 0)
private def middle (u : V) : City V := (u, 1)
private def last (u : V) : City V := (u, 2)

private def other (x : City V) : City V :=
  if x.2 = 0 then (x.1, 1) else (x.1, 0)

omit [Fintype V] [DecidableEq V] in
private theorem other_ne (x : City V) : other x ≠ x := by
  rcases x with ⟨u, i⟩
  fin_cases i <;> simp [other]

private def Adj (σ : Equiv.Perm (City V)) (x y : City V) : Prop :=
  σ x = y ∨ σ y = x

omit [Fintype V] [DecidableEq V] in
private theorem adj_symm {σ : Equiv.Perm (City V)} {x y : City V} :
    Adj σ x y ↔ Adj σ y x := by
  simp only [Adj]
  tauto

omit [Fintype V] [DecidableEq V] in
private theorem adj_cases {σ : Equiv.Perm (City V)} {x y : City V} (h : Adj σ x y) :
    y = σ x ∨ y = σ.symm x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr ((Equiv.eq_symm_apply (e := σ)).mpr h)

omit [Fintype V] [DecidableEq V] in
private theorem succ_of_two_adj {σ : Equiv.Perm (City V)} {x y z : City V}
    (hy : Adj σ x y) (hz : Adj σ x z) (hyz : y ≠ z) : σ x = y ∨ σ x = z := by
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact Or.inl hy
  · exact Or.inl hy
  · exact Or.inr hz
  · exfalso
    apply hyz
    exact σ.injective (hy.trans hz.symm)

omit [Fintype V] [DecidableEq V] in
private theorem third_adj_eq {σ : Equiv.Perm (City V)} {x y z w : City V}
    (hy : Adj σ x y) (hz : Adj σ x z) (hw : Adj σ x w)
    (hyz : y ≠ z) : w = y ∨ w = z := by
  have hs := succ_of_two_adj hy hz hyz
  rcases hw with hw | hw
  · rcases hs with hs | hs
    · exact Or.inl (hw.symm.trans hs)
    · exact Or.inr (hw.symm.trans hs)
  · rcases hs with hs | hs
    · have hz' : σ z = x := by
        rcases hz with hz | hz
        · exact False.elim (hyz (hs.symm.trans hz))
        · exact hz
      exact Or.inr (σ.injective (hw.trans hz'.symm))
    · have hy' : σ y = x := by
        rcases hy with hy | hy
        · exact False.elim (hyz (hy.symm.trans hs))
        · exact hy
      exact Or.inl (σ.injective (hw.trans hy'.symm))

omit [Fintype V] in
private theorem no_fixed
    {σ : Equiv.Perm (City V)}
    (hconn : ∀ s : City V → Bool, (∀ i, s (σ i) = s i) → ∀ i j, s i = s j)
    (x y : City V) (hy : y ≠ x) : σ x ≠ x := by
  intro hx
  let s : City V → Bool := fun z ↦ decide (z = x)
  have hs : ∀ i, s (σ i) = s i := by
    intro i
    simp only [s, decide_eq_decide]
    constructor
    · intro hi
      apply σ.injective
      rw [hi, hx]
    · rintro rfl
      exact hx
  have h := hconn s hs x y
  simp [s, hy] at h

omit [Fintype V] in
private theorem no_two_cycle
    {σ : Equiv.Perm (City V)}
    (hconn : ∀ s : City V → Bool, (∀ i, s (σ i) = s i) → ∀ i j, s i = s j)
    {x y z : City V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ (σ x = y ∧ σ y = x) := by
  rintro ⟨hxy', hyx'⟩
  let s : City V → Bool := fun w ↦ decide (w = x ∨ w = y)
  have hs : ∀ i, s (σ i) = s i := by
    intro i
    simp only [s, decide_eq_decide]
    constructor
    · rintro (hi | hi)
      · right
        exact σ.injective (hi.trans hyx'.symm)
      · left
        exact σ.injective (hi.trans hxy'.symm)
    · rintro (rfl | rfl)
      · exact Or.inr hxy'
      · exact Or.inl hyx'
  have h := hconn s hs x z
  have hz : ¬ (z = x ∨ z = y) := by
    rintro (h | h)
    · exact hxz h.symm
    · exact hyz h.symm
  simp [s, hxy, hz] at h

omit [Fintype V] [DecidableEq V] in
private theorem unit_middle {A : V → V → Prop} {u : V} {x : City V}
    (h : unit A (middle u) x) : x = first u ∨ x = last u := by
  rcases x with ⟨v, j⟩
  fin_cases j <;> simp [unit, internal, directed, middle, first, last] at h ⊢ <;> aesop

omit [Fintype V] [DecidableEq V] in
private theorem unit_last {A : V → V → Prop} {u : V} {x : City V}
    (h : unit A (last u) x) (hne : x ≠ middle u) :
    ∃ v, x = first v ∧ A u v := by
  rcases x with ⟨v, j⟩
  fin_cases j <;> simp [unit, internal, directed, middle, first, last] at h hne ⊢ <;> aesop

omit [Fintype V] [DecidableEq V] in
private theorem unit_first {A : V → V → Prop} {u : V} {x : City V}
    (h : unit A (first u) x) (hne : x ≠ middle u) :
    ∃ v, x = last v ∧ A v u := by
  rcases x with ⟨v, j⟩
  fin_cases j <;> simp [unit, internal, directed, middle, first, last] at h hne ⊢ <;> aesop

def bad (A : V → V → Prop) (σ : Equiv.Perm (City V)) : Finset (City V) :=
  univ.filter fun x ↦ cost A x (σ x) = 2

def dirty (A : V → V → Prop) (σ : Equiv.Perm (City V)) : Finset V :=
  (bad A σ).image Prod.fst ∪ (bad A σ).image (fun x ↦ (σ x).1)

private def extracted (A : V → V → Prop) (σ : Equiv.Perm (City V)) (u v : V) : Prop :=
  cost A (last u) (first v) = 1 ∧ Adj σ (last u) (first v)

omit [Fintype V] [DecidableEq V] in
private theorem extracted_subgraph {A : V → V → Prop} {σ : Equiv.Perm (City V)}
    {u v : V} (h : extracted A σ u v) : A u v := by
  have hu := (cost_eq_one_iff A).mp h.1
  obtain ⟨w, hw, hA⟩ := unit_last hu.2 (by simp [first, middle])
  have : v = w := by simpa [first] using congrArg Prod.fst hw
  simpa [this] using hA

private theorem clean_succ_cost
    {A : V → V → Prop} {σ : Equiv.Perm (City V)}
    (hconn : ∀ s : City V → Bool, (∀ i, s (σ i) = s i) → ∀ i j, s i = s j)
    {u : V} (hu : u ∉ dirty A σ) (i : Fin 3) :
    cost A (u, i) (σ (u, i)) = 1 := by
  have hne : σ (u, i) ≠ (u, i) := no_fixed hconn (u, i) (other (u, i)) (other_ne _)
  by_contra h
  have htwo : cost A (u, i) (σ (u, i)) = 2 := by
    have hnot : ¬ unit A (u, i) (σ (u, i)) := by
      intro hunit
      exact h ((cost_eq_one_iff A).mpr ⟨hne.symm, hunit⟩)
    exact (cost_eq_two_iff A).mpr ⟨hne.symm, hnot⟩
  apply hu
  apply Finset.mem_union_left
  apply Finset.mem_image.mpr
  exact ⟨(u, i), by simp [bad, htwo], rfl⟩

private theorem clean_pred_cost
    {A : V → V → Prop} {σ : Equiv.Perm (City V)}
    (hconn : ∀ s : City V → Bool, (∀ i, s (σ i) = s i) → ∀ i j, s i = s j)
    {u : V} (hu : u ∉ dirty A σ) (i : Fin 3) :
    cost A (σ.symm (u, i)) (u, i) = 1 := by
  let x := σ.symm (u, i)
  change cost A x (u, i) = 1
  have hne : σ x ≠ x := no_fixed hconn x (other x) (other_ne _)
  have hsx : σ x = (u, i) := Equiv.apply_symm_apply σ (u, i)
  by_contra h
  have htwo : cost A x (σ x) = 2 := by
    have hnot : ¬ unit A x (σ x) := by
      intro hunit
      exact h (by
        rw [← hsx]
        exact (cost_eq_one_iff A).mpr ⟨hne.symm, hunit⟩)
    exact (cost_eq_two_iff A).mpr ⟨hne.symm, hnot⟩
  apply hu
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  exact ⟨x, by simp [bad, htwo], by simp [hsx]⟩

private theorem clean_middle_adjs
    {A : V → V → Prop} {σ : Equiv.Perm (City V)}
    (hconn : ∀ s : City V → Bool, (∀ i, s (σ i) = s i) → ∀ i j, s i = s j)
    {u : V} (hu : u ∉ dirty A σ) :
    Adj σ (middle u) (first u) ∧ Adj σ (middle u) (last u) := by
  have hsunit : unit A (middle u) (σ (middle u)) :=
    ((cost_eq_one_iff A).mp (clean_succ_cost hconn hu 1)).2
  have hpunit : unit A (middle u) (σ.symm (middle u)) := by
    rw [unit_symm]
    exact ((cost_eq_one_iff A).mp (clean_pred_cost hconn hu 1)).2
  have hs := unit_middle hsunit
  have hp := unit_middle hpunit
  have hne : σ (middle u) ≠ σ.symm (middle u) := by
    intro heq
    rcases hs with hs | hs
    · have hcycle : σ (middle u) = first u ∧ σ (first u) = middle u := by
        refine ⟨hs, ?_⟩
        rw [hs.symm.trans heq, Equiv.apply_symm_apply]
      exact no_two_cycle (x := middle u) (y := first u) (z := last u) hconn
        (by simp [middle, first]) (by simp [middle, last])
        (by simp [first, last]) hcycle
    · have hcycle : σ (middle u) = last u ∧ σ (last u) = middle u := by
        refine ⟨hs, ?_⟩
        rw [hs.symm.trans heq, Equiv.apply_symm_apply]
      exact no_two_cycle (x := middle u) (y := last u) (z := first u) hconn
        (by simp [middle, last]) (by simp [middle, first])
        (by simp [last, first]) hcycle
  have has : Adj σ (middle u) (σ (middle u)) := Or.inl rfl
  have hap : Adj σ (middle u) (σ.symm (middle u)) :=
    Or.inr (Equiv.apply_symm_apply σ (middle u))
  rcases hs with hs | hs <;> rcases hp with hp | hp
  · exact False.elim (hne (hs.trans hp.symm))
  · simpa [hs, hp] using And.intro has hap
  · simpa [hs, hp] using And.intro hap has
  · exact False.elim (hne (hs.trans hp.symm))

private theorem clean_outgoing
    {A : V → V → Prop} {σ : Equiv.Perm (City V)}
    (hconn : ∀ s : City V → Bool, (∀ i, s (σ i) = s i) → ∀ i j, s i = s j)
    {u : V} (hu : u ∉ dirty A σ) : ∃! v, extracted A σ u v := by
  have hm : Adj σ (last u) (middle u) := adj_symm.mpr (clean_middle_adjs hconn hu).2
  have hex : ∃ v, extracted A σ u v := by
    by_cases hs : σ (last u) = middle u
    · let x := σ.symm (last u)
      have hxne : x ≠ middle u := by
        intro hx
        have hcycle : σ (last u) = middle u ∧ σ (middle u) = last u := by
          refine ⟨hs, ?_⟩
          rw [← hx, Equiv.apply_symm_apply]
        exact no_two_cycle (x := last u) (y := middle u) (z := first u) hconn
          (by simp [last, middle]) (by simp [last, first])
          (by simp [middle, first]) hcycle
      have hc : cost A (last u) x = 1 := by
        rw [cost_symm]
        exact clean_pred_cost hconn hu 2
      obtain ⟨v, hv, _⟩ := unit_last ((cost_eq_one_iff A).mp hc).2 hxne
      refine ⟨v, ?_, ?_⟩
      · rw [← hv]
        exact hc
      rw [← hv]
      exact Or.inr (Equiv.apply_symm_apply σ (last u))
    · have hc := clean_succ_cost hconn hu 2
      obtain ⟨v, hv, _⟩ := unit_last ((cost_eq_one_iff A).mp hc).2 hs
      refine ⟨v, ?_, ?_⟩
      · simpa [hv] using hc
      · exact Or.inl hv
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, hv, ?_⟩
  intro w hw
  have hthird := third_adj_eq hm hv.2 hw.2 (by simp [middle, first])
  rcases hthird with hbad | heq
  · simp [middle, first] at hbad
  · simpa [first] using congrArg Prod.fst heq

private theorem clean_incoming
    {A : V → V → Prop} {σ : Equiv.Perm (City V)}
    (hconn : ∀ s : City V → Bool, (∀ i, s (σ i) = s i) → ∀ i j, s i = s j)
    {v : V} (hv : v ∉ dirty A σ) : ∃! u, extracted A σ u v := by
  have hm : Adj σ (first v) (middle v) := adj_symm.mpr (clean_middle_adjs hconn hv).1
  have hex : ∃ u, extracted A σ u v := by
    by_cases hs : σ (first v) = middle v
    · let x := σ.symm (first v)
      have hxne : x ≠ middle v := by
        intro hx
        have hcycle : σ (first v) = middle v ∧ σ (middle v) = first v := by
          refine ⟨hs, ?_⟩
          rw [← hx, Equiv.apply_symm_apply]
        exact no_two_cycle (x := first v) (y := middle v) (z := last v) hconn
          (by simp [first, middle]) (by simp [first, last])
          (by simp [middle, last]) hcycle
      have hc : cost A (first v) x = 1 := by
        rw [cost_symm]
        exact clean_pred_cost hconn hv 0
      obtain ⟨u, hu, _⟩ := unit_first ((cost_eq_one_iff A).mp hc).2 hxne
      refine ⟨u, ?_, ?_⟩
      · rw [cost_symm]
        rw [← hu]
        exact hc
      · rw [adj_symm, ← hu]
        exact Or.inr (Equiv.apply_symm_apply σ (first v))
    · have hc := clean_succ_cost hconn hv 0
      obtain ⟨u, hu, _⟩ := unit_first ((cost_eq_one_iff A).mp hc).2 hs
      refine ⟨u, ?_, ?_⟩
      · rw [cost_symm]
        simpa [hu] using hc
      · rw [adj_symm]
        exact Or.inl hu
  obtain ⟨u, hu⟩ := hex
  refine ⟨u, hu, ?_⟩
  intro w hw
  have hthird := third_adj_eq hm (adj_symm.mpr hu.2) (adj_symm.mpr hw.2)
    (by simp [middle, last])
  rcases hthird with hbad | heq
  · simp [middle, last] at hbad
  · simpa [last] using congrArg Prod.fst heq

omit [Fintype V] [DecidableEq V] in
private theorem mem_iff_succ_mem_of_two_adj
    {σ : Equiv.Perm (City V)} {S : Set (City V)}
    (hpair : ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ Adj σ x y ∧ Adj σ x z)
    (x : City V) : x ∈ S ↔ σ x ∈ S := by
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, hyz, hxy, hxz⟩ := hpair x hx
    rcases succ_of_two_adj hxy hxz hyz with h | h
    · simpa [h] using hy
    · simpa [h] using hz
  · intro hsx
    obtain ⟨y, hy, z, hz, hyz, hxy, hxz⟩ := hpair (σ x) hsx
    have hxx : Adj σ (σ x) x := Or.inr rfl
    rcases third_adj_eq hxy hxz hxx hyz with h | h
    · simpa [h] using hy
    · simpa [h] using hz

private theorem exists_ne_two (hcard : 3 ≤ Fintype.card V) (u v : V) :
    ∃ w, w ≠ u ∧ w ≠ v := by
  by_contra h
  push_neg at h
  have hsub : (univ : Finset V) ⊆ {u, v} := by
    intro w _
    rw [mem_insert, mem_singleton]
    by_cases hwu : w = u
    · exact Or.inl hwu
    · exact Or.inr (h w hwu)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ] at hle
  have hpair : ({u, v} : Finset V).card ≤ 2 := by
    simpa using Finset.card_insert_le u ({v} : Finset V)
  omega

private theorem no_clean_reverse
    {A : V → V → Prop} (hloop : ∀ u, ¬ A u u)
    {σ : Equiv.Perm (City V)}
    (hconn : ∀ s : City V → Bool, (∀ i, s (σ i) = s i) → ∀ i j, s i = s j)
    (hcard : 3 ≤ Fintype.card V) {u v : V}
    (hu : u ∉ dirty A σ) (hv : v ∉ dirty A σ)
    (huv : extracted A σ u v) : ¬ extracted A σ v u := by
  intro hvu
  have huv_ne : u ≠ v := by
    intro h
    subst v
    exact hloop u (extracted_subgraph huv)
  have huadj := clean_middle_adjs hconn hu
  have hvadj := clean_middle_adjs hconn hv
  let S : Set (City V) := {x | x.1 = u ∨ x.1 = v}
  have hpair : ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      y ≠ z ∧ Adj σ x y ∧ Adj σ x z := by
    rintro ⟨w, i⟩ hx
    change w = u ∨ w = v at hx
    rcases hx with hwu | hwv
    · subst w
      fin_cases i
      · refine ⟨middle u, by simp [S, middle], last v, by simp [S, last], ?_, ?_, ?_⟩
        · simp [middle, last]
        · exact adj_symm.mpr huadj.1
        · exact adj_symm.mpr hvu.2
      · refine ⟨first u, by simp [S, first], last u, by simp [S, last], ?_, huadj.1, huadj.2⟩
        simp [first, last]
      · refine ⟨middle u, by simp [S, middle], first v, by simp [S, first], ?_, ?_, huv.2⟩
        · simp [middle, first]
        · exact adj_symm.mpr huadj.2
    · subst w
      fin_cases i
      · refine ⟨middle v, by simp [S, middle], last u, by simp [S, last], ?_, ?_, ?_⟩
        · simp [middle, last]
        · exact adj_symm.mpr hvadj.1
        · exact adj_symm.mpr huv.2
      · refine ⟨first v, by simp [S, first], last v, by simp [S, last], ?_, hvadj.1, hvadj.2⟩
        simp [first, last]
      · refine ⟨middle v, by simp [S, middle], first u, by simp [S, first], ?_, ?_, hvu.2⟩
        · simp [middle, first]
        · exact adj_symm.mpr hvadj.2
  obtain ⟨w, hwu, hwv⟩ := exists_ne_two hcard u v
  let s : City V → Bool := fun x ↦ decide (x ∈ S)
  have hs : ∀ x, s (σ x) = s x := by
    intro x
    simp only [s, decide_eq_decide]
    exact (mem_iff_succ_mem_of_two_adj hpair x).symm
  have h := hconn s hs (first u) (first w)
  have hin : first u ∈ S := by simp [S, first]
  have hout : first w ∉ S := by simp [S, first, hwu, hwv]
  simp [s, hin, hout] at h

/-- The same permutation gives tour prices and local errors. -/
theorem tour_support (A : V → V → Prop) (hloop : ∀ u, ¬ A u u)
    (hcard : 3 ≤ Fintype.card V) {a : City V} {l : List (City V)}
    (ht : IsTour a l) :
    ∃ (σ : Equiv.Perm (City V)) (R : V → V → Prop),
      (∀ c, pathCost c a l a = ∑ x, c x (σ x)) ∧
      (∀ x, x ≠ σ x) ∧
      (∀ u v, R u v → A u v) ∧
      (∀ u ∉ dirty A σ, ∃! v, R u v) ∧
      (∀ v ∉ dirty A σ, ∃! u, R u v) ∧
      (∀ u ∉ dirty A σ, ∀ v ∉ dirty A σ, R u v → ¬ R v u) := by
  obtain ⟨σ, harcs, hconn, _⟩ := exists_perm_of_isTour a l ht
  have harcset : (arcs a l a).toFinset =
      univ.image (fun x : City V ↦ (x, σ x)) := by
    ext e
    rcases e with ⟨x, y⟩
    simp only [List.mem_toFinset, harcs, mem_image, mem_univ, true_and,
      Prod.mk.injEq, exists_eq_left]
  refine ⟨σ,extracted A σ,?_,fun x => (no_fixed hconn x (other x) (other_ne _)).symm,
    fun _ _ h => extracted_subgraph h,fun _ hu => clean_outgoing hconn hu,
    fun _ hv => clean_incoming hconn hv,
    fun _ hu _ hv huv => no_clean_reverse hloop hconn hcard hu hv huv⟩
  intro c
  calc
    pathCost c a l a = ∑ e ∈ (arcs a l a).toFinset, c e.1 e.2 :=
      (sum_arcs_eq_pathCost c a l ht).symm
    _ = ∑ e ∈ univ.image (fun x : City V ↦ (x, σ x)), c e.1 e.2 := by rw [harcset]
    _ = ∑ x, c x (σ x) := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      exact congrArg Prod.fst hxy

/-- A triple-city tour gives a directed cycle relation on the clean vertices. -/
theorem tour_reduction (A : V → V → Prop) (hloop : ∀ u, ¬ A u u)
    (hcard : 3 ≤ Fintype.card V) {a : City V} {l : List (City V)}
    (ht : IsTour a l) :
    ∃ (D : Finset V) (R : V → V → Prop),
      (D.card : ℝ) ≤
        2 * (pathCost (cost A) a l a - (Fintype.card (City V) : ℝ)) ∧
      (∀ u v, R u v → A u v) ∧
      (∀ u ∉ D, ∃! v, R u v) ∧
      (∀ v ∉ D, ∃! u, R u v) ∧
      (∀ u ∉ D, ∀ v ∉ D, R u v → ¬ R v u) := by
  obtain ⟨σ,R,hpath,hfix,hreg⟩ := tour_support A hloop hcard ht
  have hcost (x : City V) :
      cost A x (σ x) = 1 + if x ∈ bad A σ then 1 else 0 := by
    have hne : x ≠ σ x := hfix x
    by_cases hu : unit A x (σ x)
    · simp [cost, bad, hne, hu]
    · simp [cost, bad, hne, hu]
      norm_num
  have hpath_bad : pathCost (cost A) a l a =
      (Fintype.card (City V) : ℝ) + ((bad A σ).card : ℝ) := by
    rw [hpath]
    calc
      (∑ x, cost A x (σ x)) = ∑ x, (1 + if x ∈ bad A σ then 1 else 0) := by
        apply sum_congr rfl
        intro x _
        exact hcost x
      _ = (Fintype.card (City V) : ℝ) + ((bad A σ).card : ℝ) := by
        have hb : (∑ x : City V, if x ∈ bad A σ then (1 : ℝ) else 0) =
            ((bad A σ).card : ℝ) := by
          simp
        rw [sum_add_distrib, hb]
        simp
  have hdirty : (dirty A σ).card ≤ 2 * (bad A σ).card := by
    calc
      (dirty A σ).card ≤
          ((bad A σ).image Prod.fst).card +
            ((bad A σ).image (fun x ↦ (σ x).1)).card := by
        exact Finset.card_union_le _ _
      _ ≤ (bad A σ).card + (bad A σ).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (bad A σ).card := by omega
  refine ⟨dirty A σ,R,?_,hreg⟩
  rw [hpath_bad]
  norm_num
  exact_mod_cast hdirty

#print axioms tour_reduction

end

end TripleMetric
