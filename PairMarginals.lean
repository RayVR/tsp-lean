import PairFlow
import CombGap
import TightConditioning

namespace PairMarginals

open Finset FractionalCuts LiftedSubtour PairCycle SelectedCutTours

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Read a directed column link in the orientation used by `PairFlow`. -/
def linkFlow (x : I × Bool → I × Bool → ℝ) (i j : I) (b b' : Bool) : ℝ :=
  x (i, !b) (j, b')

theorem columns_disjoint {i j : I} (hij : i ≠ j) :
    Disjoint (CombGap.column i) (CombGap.column j) := by
  exact disjoint_left.mpr fun v hi hj => hij ((CombGap.in_column.mp hi).symm.trans
    (CombGap.in_column.mp hj))

private theorem tight_crossWeight {q : ℝ} {x : I × Bool → I × Bool → ℝ}
    (hx : feasible q x) {A B : Finset (I × Bool)} (hAB : Disjoint A B)
    (hA : cutWeight x A = 2 * q) (hB : cutWeight x B = 2 * q)
    (hU : cutWeight x (A ∪ B) = 2 * q) :
    crossWeight x A B = q := by
  have hBc : Disjoint B (A ∪ B)ᶜ := disjoint_left.mpr fun v hv hc =>
    mem_compl.mp hc (mem_union_right A hv)
  have hAc : Disjoint A (A ∪ B)ᶜ := disjoint_left.mpr fun v hv hc =>
    mem_compl.mp hc (mem_union_left B hv)
  have hAcompl : Aᶜ = B ∪ (A ∪ B)ᶜ := by
    ext v
    simp only [mem_compl, mem_union]
    constructor
    · intro hv
      by_cases hb : v ∈ B
      · exact Or.inl hb
      · exact Or.inr (by simp [hv, hb])
    · rintro (hb | hv)
      · exact fun ha => disjoint_left.mp hAB ha hb
      · exact fun ha => hv (Or.inl ha)
  have hBcompl : Bᶜ = A ∪ (A ∪ B)ᶜ := by
    ext v
    simp only [mem_compl, mem_union]
    constructor
    · intro hv
      by_cases ha : v ∈ A
      · exact Or.inl ha
      · exact Or.inr (by simp [ha, hv])
    · rintro (ha | hv)
      · exact fun hb => disjoint_left.mp hAB ha hb
      · exact fun hb => hv (Or.inr hb)
  have heqA : cutWeight x A = crossWeight x A B + crossWeight x A (A ∪ B)ᶜ := by
    rw [cutWeight, hAcompl, crossWeight_union_right hBc]
  have heqB : cutWeight x B = crossWeight x A B + crossWeight x B (A ∪ B)ᶜ := by
    rw [cutWeight, hBcompl, crossWeight_union_right hAc, crossWeight_symm hx.symm]
  have heqU : cutWeight x (A ∪ B) =
      crossWeight x A (A ∪ B)ᶜ + crossWeight x B (A ∪ B)ᶜ := by
    rw [cutWeight, crossWeight_union_left hAB]
  linarith

theorem link_sum_eq_crossWeight (x : I × Bool → I × Bool → ℝ) (i j : I) :
    (∑ b, ∑ b', linkFlow x i j b b') =
      crossWeight x (CombGap.column i) (CombGap.column j) := by
  simp only [linkFlow, crossWeight, CombGap.column, sum_filter,
    Fintype.sum_prod_type]
  simp
  simp_rw [Finset.sum_add_distrib]
  simp
  ring

/-- Three tight cuts give total link flow `q` between two columns. -/
theorem link_total_of_tight {q : ℝ} {x : I × Bool → I × Bool → ℝ}
    (hx : feasible q x) {i j : I} (hij : i ≠ j)
    (hi : cutWeight x (CombGap.column i) = 2 * q)
    (hj : cutWeight x (CombGap.column j) = 2 * q)
    (hijCut : cutWeight x (CombGap.column i ∪ CombGap.column j) = 2 * q) :
    ∑ b, ∑ b', linkFlow x i j b b' = q := by
  rw [link_sum_eq_crossWeight]
  exact tight_crossWeight hx (columns_disjoint hij) hi hj hijCut

private def externalMass (x : I × Bool → I × Bool → ℝ) (i : I) (b : Bool) : ℝ :=
  ∑ v ∈ (CombGap.column i)ᶜ, x (i, b) v

private def neighborMass (x : I × Bool → I × Bool → ℝ)
    (i : I) (b : Bool) (j : I) : ℝ :=
  ∑ v ∈ CombGap.column j, x (i, b) v

private theorem external_pair_eq_cut (x : I × Bool → I × Bool → ℝ) (i : I) :
    externalMass x i false + externalMass x i true = cutWeight x (CombGap.column i) := by
  simp only [externalMass, cutWeight, crossWeight, CombGap.column, sum_filter,
    Fintype.sum_prod_type]
  simp
  ring

private theorem neighbor_pair_eq_crossWeight (x : I × Bool → I × Bool → ℝ) (i j : I) :
    neighborMass x i false j + neighborMass x i true j =
      crossWeight x (CombGap.column i) (CombGap.column j) := by
  simp only [neighborMass, crossWeight, CombGap.column, sum_filter,
    Fintype.sum_prod_type]
  simp
  ring

private theorem neighborMass_eq (x : I × Bool → I × Bool → ℝ) (i : I) (b : Bool)
    (j : I) : neighborMass x i b j = x (i, b) (j, false) + x (i, b) (j, true) := by
  simp only [neighborMass, CombGap.column, sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [Finset.sum_add_distrib]
  simp
  ring

private theorem neighbor_add_le_external {q : ℝ} {x : I × Bool → I × Bool → ℝ}
    (hx : feasible q x) {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (b : Bool) :
    neighborMass x j b i + neighborMass x j b k ≤ externalMass x j b := by
  have hd := columns_disjoint (i := i) (j := k) hik
  have hsub : CombGap.column i ∪ CombGap.column k ⊆ (CombGap.column j)ᶜ := by
    intro v hv
    rw [mem_compl]
    intro hj
    rcases mem_union.mp hv with hi | hk
    · exact hij ((CombGap.in_column.mp hi).symm.trans (CombGap.in_column.mp hj))
    · exact hjk ((CombGap.in_column.mp hj).symm.trans (CombGap.in_column.mp hk))
  simp only [neighborMass, externalMass]
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hx.nonneg_x (j, b) v

private theorem degree_split {q : ℝ} {x : I × Bool → I × Bool → ℝ}
    (hx : feasible q x) (i : I) (b : Bool) :
    x (i, b) (i, !b) + externalMass x i b = 2 * q := by
  have hr := hx.row_sum (i, b)
  rw [← sum_add_sum_compl (CombGap.column i) (x (i, b))] at hr
  have hin : ∑ v ∈ CombGap.column i, x (i, b) v = x (i, b) (i, !b) := by
    simp only [CombGap.column, sum_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    simp only [Finset.sum_add_distrib]
    cases b <;> simp [hx.diag]
  rw [hin] at hr
  exact hr

private theorem marginal_balance_of_tight {q : ℝ}
    {x : I × Bool → I × Bool → ℝ} (hx : feasible q x) {i j k : I}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hj : cutWeight x (CombGap.column j) = 2 * q)
    (hji : crossWeight x (CombGap.column j) (CombGap.column i) = q)
    (hjkWeight : crossWeight x (CombGap.column j) (CombGap.column k) = q) :
    ∀ b, PairFlow.columnMass (linkFlow x) i j b =
      PairFlow.rowMass (linkFlow x) j k b := by
  have hext := external_pair_eq_cut x j
  rw [hj] at hext
  have hiPair := neighbor_pair_eq_crossWeight x j i
  have hkPair := neighbor_pair_eq_crossWeight x j k
  rw [hji] at hiPair
  rw [hjkWeight] at hkPair
  have hleF := neighbor_add_le_external hx hij hik hjk false
  have hleT := neighbor_add_le_external hx hij hik hjk true
  have heqF : neighborMass x j false i + neighborMass x j false k =
      externalMass x j false := by linarith
  have heqT : neighborMass x j true i + neighborMass x j true k =
      externalMass x j true := by linarith
  have hdegF := degree_split hx j false
  have hdegT := degree_split hx j true
  simp only [Bool.not_false, Bool.not_true] at hdegF hdegT
  rw [hx.symm (j, false) (j, true)] at hdegF
  have hextEq : externalMass x j false = externalMass x j true := by linarith
  intro b
  cases b
  · have hbal : neighborMass x j false i = neighborMass x j true k := by linarith
    rw [neighborMass_eq, neighborMass_eq] at hbal
    simp only [PairFlow.columnMass, PairFlow.rowMass, linkFlow, Fintype.sum_bool,
      Bool.not_false, Bool.not_true]
    rw [hx.symm (i, false) (j, false), hx.symm (i, true) (j, false)]
    linarith
  · have hbal : neighborMass x j true i = neighborMass x j false k := by linarith
    rw [neighborMass_eq, neighborMass_eq] at hbal
    simp only [PairFlow.columnMass, PairFlow.rowMass, linkFlow, Fintype.sum_bool,
      Bool.not_false, Bool.not_true]
    rw [hx.symm (i, false) (j, true), hx.symm (i, true) (j, true)]
    linarith

private theorem outside_entry_zero {q : ℝ} {x : I × Bool → I × Bool → ℝ}
    (hx : feasible q x) {i j k z : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hzj : z ≠ j) (hzi : z ≠ i) (hzk : z ≠ k)
    (hj : cutWeight x (CombGap.column j) = 2 * q)
    (hji : crossWeight x (CombGap.column j) (CombGap.column i) = q)
    (hjkWeight : crossWeight x (CombGap.column j) (CombGap.column k) = q)
    (b b' : Bool) : x (j, b) (z, b') = 0 := by
  have hext := external_pair_eq_cut x j
  rw [hj] at hext
  have hiPair := neighbor_pair_eq_crossWeight x j i
  have hkPair := neighbor_pair_eq_crossWeight x j k
  rw [hji] at hiPair
  rw [hjkWeight] at hkPair
  have hleF := neighbor_add_le_external hx hij hik hjk false
  have hleT := neighbor_add_le_external hx hij hik hjk true
  have heqF : neighborMass x j false i + neighborMass x j false k =
      externalMass x j false := by linarith
  have heqT : neighborMass x j true i + neighborMass x j true k =
      externalMass x j true := by linarith
  let S := CombGap.column i ∪ CombGap.column k
  let E := (CombGap.column j)ᶜ
  have hsub : S ⊆ E := by
    intro v hv
    rw [mem_compl]
    intro hjv
    rcases mem_union.mp hv with hiv | hkv
    · exact hij ((CombGap.in_column.mp hiv).symm.trans (CombGap.in_column.mp hjv))
    · exact hjk ((CombGap.in_column.mp hjv).symm.trans (CombGap.in_column.mp hkv))
  have hsumS : ∑ v ∈ S, x (j, b) v =
      neighborMass x j b i + neighborMass x j b k := by
    rw [show S = CombGap.column i ∪ CombGap.column k from rfl,
      sum_union (columns_disjoint hik)]
    rfl
  have hres : ∑ v ∈ E \ S, x (j, b) v = 0 := by
    have hsplit := sum_sdiff hsub (f := x (j, b))
    rw [hsumS] at hsplit
    dsimp only [E, externalMass] at hsplit
    dsimp only [externalMass] at heqF heqT
    cases b <;> linarith
  have hzE : (z, b') ∈ E := by simp [E, hzj]
  have hzS : (z, b') ∉ S := by simp [S, hzi, hzk]
  exact (sum_eq_zero_iff_of_nonneg
    (fun v _ => hx.nonneg_x (j, b) v)).mp hres (z, b') (mem_sdiff.mpr ⟨hzE, hzS⟩)

/-- The cycle has distinct link endpoints and distinct adjacent neighbors. -/
structure IsSeparatedCycle (r : I) (l : List I) : Prop where
  columnOrder : IsColumnOrder (r :: l)
  link_ne : ∀ i j, (i, j) ∈ arcs r l r → i ≠ j
  neighbor_ne : ∀ i j k, (i, j) ∈ arcs r l r → (j, k) ∈ arcs r l r → i ≠ k

private theorem offcycle_zero {q : ℝ} {x : I × Bool → I × Bool → ℝ}
    (hx : feasible q x) {r : I} {l : List I} (hcycle : IsSeparatedCycle r l)
    (hcolumn : ∀ i, cutWeight x (CombGap.column i) = 2 * q)
    (hpair : ∀ i k, (i, k) ∈ arcs r l r →
      cutWeight x (CombGap.column i ∪ CombGap.column k) = 2 * q)
    {a z : I} (haz : a ≠ z)
    (hn : (a, z) ∉ arcs r l r) (hn' : (z, a) ∉ arcs r l r)
    (b b' : Bool) : x (a, b) (z, b') = 0 := by
  let A := arcs r l r
  have hfst : A.map Prod.fst = r :: l := by
    unfold A arcs
    rw [List.map_fst_zip (by simp)]
  have hsnd : A.map Prod.snd = l ++ [r] := by
    unfold A arcs
    rw [List.map_snd_zip (by simp)]
  have haCols : a ∈ r :: l := hcycle.columnOrder.2.2 a
  have haTargets : a ∈ l ++ [r] := by
    rcases List.mem_cons.mp haCols with rfl | ha
    · simp
    · exact List.mem_append_left [r] ha
  have haSource : a ∈ A.map Prod.fst := hfst.symm ▸ haCols
  have haTarget : a ∈ A.map Prod.snd := hsnd.symm ▸ haTargets
  obtain ⟨⟨a', k⟩, hak, heq⟩ := List.mem_map.mp haSource
  simp only at heq
  subst a'
  obtain ⟨⟨i, a'⟩, hia, heq⟩ := List.mem_map.mp haTarget
  simp only at heq
  subst a'
  have hia' : (i, a) ∈ arcs r l r := hia
  have hak' : (a, k) ∈ arcs r l r := hak
  have hzi : z ≠ i := fun h => hn' (h ▸ hia')
  have hzk : z ≠ k := fun h => hn (h ▸ hak')
  have hai := hcycle.link_ne i a hia'
  have hakne := hcycle.link_ne a k hak'
  have hik := hcycle.neighbor_ne i a k hia' hak'
  have haiWeight : crossWeight x (CombGap.column a) (CombGap.column i) = q := by
    apply tight_crossWeight hx (columns_disjoint hai.symm) (hcolumn a) (hcolumn i)
    rw [union_comm]
    exact hpair i a hia'
  have hakWeight : crossWeight x (CombGap.column a) (CombGap.column k) = q :=
    tight_crossWeight hx (columns_disjoint hakne) (hcolumn a) (hcolumn k)
      (hpair a k hak')
  exact outside_entry_zero hx hai hakne hik haz.symm hzi hzk
    (hcolumn a) haiWeight hakWeight b b'

private def blockCost (c x : I × Bool → I × Bool → ℝ) (i j : I) : ℝ :=
  ∑ b, ∑ b', c (i, b) (j, b') * x (i, b) (j, b')

omit [Fintype I] [DecidableEq I] in
private theorem blockCost_symm {c x : I × Bool → I × Bool → ℝ}
    (hc : ∀ u v, c u v = c v u) (hx : ∀ u v, x u v = x v u) (i j : I) :
    blockCost c x i j = blockCost c x j i := by
  simp only [blockCost, Fintype.sum_bool]
  rw [hc (i, false) (j, false), hc (i, false) (j, true),
    hc (i, true) (j, false), hc (i, true) (j, true),
    hx (i, false) (j, false), hx (i, false) (j, true),
    hx (i, true) (j, false), hx (i, true) (j, true)]
  ring

omit [DecidableEq I] in
private theorem blockCost_diag {q : ℝ} {x : I × Bool → I × Bool → ℝ}
    (hx : feasible q x) {c : I × Bool → I × Bool → ℝ}
    (hc : ∀ u v, c u v = c v u) (i : I) :
    blockCost c x i i = 2 * (c (i, false) (i, true) * x (i, false) (i, true)) := by
  simp only [blockCost, Fintype.sum_bool]
  rw [hx.diag, hx.diag, hc (i, true) (i, false), hx.symm (i, true) (i, false)]
  ring

omit [Fintype I] [DecidableEq I] in
private theorem link_block_eq (c x : I × Bool → I × Bool → ℝ) (i j : I) :
    (∑ b, ∑ b', linkFlow x i j b b' * c (i, !b) (j, b')) = blockCost c x i j := by
  simp only [linkFlow, blockCost, Fintype.sum_bool, Bool.not_false, Bool.not_true]
  ring

omit [DecidableEq I] in
private theorem objective_eq_blocks (c x : I × Bool → I × Bool → ℝ) :
    objective c x = (1 / 2 : ℝ) * ∑ i, ∑ j, blockCost c x i j := by
  unfold objective blockCost
  simp only [Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem vertical_eq_q {q : ℝ} {x : I × Bool → I × Bool → ℝ}
    (hx : feasible q x) (i : I)
    (hi : cutWeight x (CombGap.column i) = 2 * q) : x (i, false) (i, true) = q := by
  have he := external_pair_eq_cut x i
  rw [hi] at he
  have hf := degree_split hx i false
  have ht := degree_split hx i true
  simp only [Bool.not_false, Bool.not_true] at hf ht
  rw [hx.symm (i, true) (i, false)] at ht
  linarith

omit [Fintype I] [DecidableEq I] in
private theorem transition_eq_block {q : ℝ} {x : I × Bool → I × Bool → ℝ}
    (c : I × Bool → I × Bool → ℝ) (hc : ∀ u v, c u v = c v u)
    (i j : I) (htotal : ∑ b, ∑ b', linkFlow x i j b b' = q) :
    PairFlow.transitionCost c (linkFlow x) i j =
      blockCost c x i j + q * c (j, false) (j, true) := by
  unfold PairFlow.transitionCost
  rw [show (∑ b, ∑ b', linkFlow x i j b b' *
      (c (i, !b) (j, b') + c (j, b') (j, !b'))) =
      (∑ b, ∑ b', linkFlow x i j b b' * c (i, !b) (j, b')) +
      ∑ b, ∑ b', linkFlow x i j b b' * c (j, b') (j, !b') by
        simp_rw [mul_add, Finset.sum_add_distrib]]
  rw [link_block_eq]
  simp only [Fintype.sum_bool, Bool.not_false, Bool.not_true] at htotal ⊢
  rw [hc (j, true) (j, false)]
  rw [← htotal]
  ring

omit [Fintype I] [DecidableEq I] in
private theorem closing_eq_block (c x : I × Bool → I × Bool → ℝ) (i r : I) :
    PairFlow.closingCost c (linkFlow x) i r = blockCost c x i r := by
  unfold PairFlow.closingCost
  exact link_block_eq c x i r

omit [Fintype I] [DecidableEq I] in
private theorem flowCost_eq_lists {q : ℝ} {x : I × Bool → I × Bool → ℝ}
    (c : I × Bool → I × Bool → ℝ) (hc : ∀ u v, c u v = c v u)
    (root i : I) (tail : List I)
    (htotal : ∀ a z, (a, z) ∈ arcs i tail root →
      ∑ b, ∑ b', linkFlow x a z b b' = q) :
    q * c (i, false) (i, true) + PairFlow.flowCost c root (linkFlow x) i tail =
      ((i :: tail).map fun a => q * c (a, false) (a, true)).sum +
        ((arcs i tail root).map (fun e => blockCost c x e.1 e.2)).sum := by
  induction tail generalizing i with
  | nil =>
      simp only [PairFlow.flowCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, arcs_nil]
      rw [closing_eq_block]
  | cons j tail ih =>
      have hij : ∑ b, ∑ b', linkFlow x i j b b' = q := htotal i j (by simp)
      have htail : ∀ a z, (a, z) ∈ arcs j tail root →
          ∑ b, ∑ b', linkFlow x a z b b' = q := by
        intro a z haz
        exact htotal a z (by simp [haz])
      have hrec := ih j htail
      simp only [List.map_cons, List.sum_cons] at hrec
      simp only [PairFlow.flowCost, List.map_cons, List.sum_cons, arcs_cons]
      rw [transition_eq_block c hc i j hij]
      linear_combination hrec

private theorem blocks_sum_eq_cycle {q : ℝ} {x : I × Bool → I × Bool → ℝ}
    (hx : feasible q x) (c : I × Bool → I × Bool → ℝ)
    (hc : ∀ u v, c u v = c v u) {r : I} {l : List I}
    (hcycle : IsSeparatedCycle r l)
    (hcolumn : ∀ i, cutWeight x (CombGap.column i) = 2 * q)
    (hpair : ∀ i k, (i, k) ∈ arcs r l r →
      cutWeight x (CombGap.column i ∪ CombGap.column k) = 2 * q) :
    (∑ i, ∑ j, blockCost c x i j) =
      2 * (∑ i, c (i, false) (i, true) * x (i, false) (i, true)) +
      2 * ((arcs r l r).map (fun e => blockCost c x e.1 e.2)).sum := by
  let A := arcs r l r
  let E := A.toFinset
  let R := E.image Prod.swap
  let D := univ.image fun i : I => (i, i)
  have htour : TSPRealTours.IsTour r l := by
    rcases hcycle.columnOrder with ⟨_, hnd, hall⟩
    rcases List.nodup_cons.mp hnd with ⟨hr, hl⟩
    exact ⟨hl, hr, fun v => List.mem_cons.mp (hall v)⟩
  have hA : A.Nodup := List.Nodup.of_map Prod.fst (arcs_nodup htour).1
  have hER : Disjoint E R := by
    apply disjoint_left.mpr
    intro e he heR
    obtain ⟨f, hf, hswap⟩ := mem_image.mp heR
    have heA : e ∈ arcs r l r := by simpa [E, A] using he
    have hfA : f ∈ arcs r l r := by simpa [E, A] using hf
    rcases e with ⟨i, j⟩
    rcases f with ⟨k, z⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hswap
    rcases hswap with ⟨hzi, hkj⟩
    subst z
    subst k
    exact (hcycle.neighbor_ne i j i heA hfA) rfl
  have hDE : Disjoint D E := by
    apply disjoint_left.mpr
    intro e heD heE
    obtain ⟨i, _, rfl⟩ := mem_image.mp heD
    exact (hcycle.link_ne i i (by simpa [E, A] using heE)) rfl
  have hDR : Disjoint D R := by
    apply disjoint_left.mpr
    intro e heD heR
    obtain ⟨i, _, rfl⟩ := mem_image.mp heD
    obtain ⟨f, hf, hswap⟩ := mem_image.mp heR
    rcases f with ⟨k, z⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hswap
    rcases hswap with ⟨hzi, hki⟩
    subst z
    subst k
    exact (hcycle.link_ne i i (by simpa [E, A] using hf)) rfl
  have hzero (e : I × I) (he : e ∉ D ∪ (E ∪ R)) : blockCost c x e.1 e.2 = 0 := by
    have hne : e.1 ≠ e.2 := by
      intro h
      apply he
      exact mem_union_left _ (mem_image.mpr ⟨e.1, mem_univ _, Prod.ext rfl h⟩)
    have heA : (e.1, e.2) ∉ arcs r l r := by
      intro h
      exact he (mem_union_right D (mem_union_left R (by simpa [E, A] using h)))
    have heRev : (e.2, e.1) ∉ arcs r l r := by
      intro h
      have hs : (e.1, e.2) ∈ R := mem_image.mpr
        ⟨(e.2, e.1), by simpa [E, A] using h, by simp⟩
      exact he (mem_union_right D (mem_union_right E hs))
    unfold blockCost
    exact sum_eq_zero fun b _ => sum_eq_zero fun b' _ => by
      rw [offcycle_zero hx hcycle hcolumn hpair hne heA heRev b b', mul_zero]
  have hcover : D ∪ (E ∪ R) ⊆ (univ : Finset (I × I)) := subset_univ _
  have hsumAll : (∑ e : I × I, blockCost c x e.1 e.2) =
      ∑ e ∈ D ∪ (E ∪ R), blockCost c x e.1 e.2 := by
    exact (sum_subset hcover fun e _ he => hzero e he).symm
  have hsumD : (∑ e ∈ D, blockCost c x e.1 e.2) =
      2 * ∑ i, c (i, false) (i, true) * x (i, false) (i, true) := by
    rw [show (∑ e ∈ D, blockCost c x e.1 e.2) = ∑ i, blockCost c x i i by
      simp [D]]
    rw [show (∑ i, blockCost c x i i) =
        ∑ i, 2 * (c (i, false) (i, true) * x (i, false) (i, true)) by
      exact sum_congr rfl fun i _ => blockCost_diag hx hc i]
    simp only [← Finset.mul_sum]
  have hsumR : (∑ e ∈ R, blockCost c x e.1 e.2) =
      ∑ e ∈ E, blockCost c x e.1 e.2 := by
    rw [sum_image]
    · exact sum_congr rfl fun e _ => by
        simpa using blockCost_symm hc hx.symm e.2 e.1
    · exact fun a _ b _ h => Prod.swap_injective h
  have hDER : Disjoint D (E ∪ R) := disjoint_union_right.mpr ⟨hDE, hDR⟩
  rw [sum_union hDER, sum_union hER, hsumD, hsumR] at hsumAll
  have hsumE : (∑ e ∈ E, blockCost c x e.1 e.2) =
      (A.map (fun e => blockCost c x e.1 e.2)).sum := by
    rw [List.sum_toFinset _ hA]
  rw [hsumE] at hsumAll
  simpa [A, Fintype.sum_prod_type, two_mul] using hsumAll

/-- The explicit cycle flow expression equals the symmetric LP objective. -/
theorem flowCost_eq_objective {q : ℝ} {x : I × Bool → I × Bool → ℝ}
    (hx : feasible q x) (c : I × Bool → I × Bool → ℝ)
    (hc : ∀ u v, c u v = c v u) (r : I) (l : List I)
    (hcycle : IsSeparatedCycle r l)
    (hcolumn : ∀ i, cutWeight x (CombGap.column i) = 2 * q)
    (hpair : ∀ i k, (i, k) ∈ arcs r l r →
      cutWeight x (CombGap.column i ∪ CombGap.column k) = 2 * q) :
    q * c (r, false) (r, true) + PairFlow.flowCost c r (linkFlow x) r l =
      objective c x := by
  have htotal : ∀ i k, (i, k) ∈ arcs r l r →
      ∑ b, ∑ b', linkFlow x i k b b' = q := by
    intro i k hik
    exact link_total_of_tight hx (hcycle.link_ne i k hik) (hcolumn i) (hcolumn k)
      (hpair i k hik)
  have hflow := flowCost_eq_lists c hc r r l htotal
  have hcols : (r :: l).toFinset = (univ : Finset I) := by
    ext i
    simpa only [List.mem_toFinset, mem_univ, iff_true] using hcycle.columnOrder.2.2 i
  have hvert : ((r :: l).map fun i => q * c (i, false) (i, true)).sum =
      ∑ i, c (i, false) (i, true) * x (i, false) (i, true) := by
    rw [← List.sum_toFinset _ hcycle.columnOrder.2.1, hcols]
    exact sum_congr rfl fun i _ => by
      rw [vertical_eq_q hx i (hcolumn i)]
      ring
  rw [hvert] at hflow
  have hblocks := blocks_sum_eq_cycle hx c hc hcycle hcolumn hpair
  rw [objective_eq_blocks]
  calc
    q * c (r, false) (r, true) + PairFlow.flowCost c r (linkFlow x) r l =
        (∑ i, c (i, false) (i, true) * x (i, false) (i, true)) +
          ((arcs r l r).map (fun e => blockCost c x e.1 e.2)).sum := hflow
    _ = (1 / 2 : ℝ) * ∑ i, ∑ j, blockCost c x i j := by rw [hblocks]; ring

omit [DecidableEq I] in
private theorem entry_zero_of_fixed_total {q : ℝ}
    {x : I × Bool → I × Bool → ℝ} (hx : feasible q x) {i j : I} {b₀ b₁ : Bool}
    (htotal : ∑ b, ∑ b', linkFlow x i j b b' = q)
    (hfixed : linkFlow x i j b₀ b₁ = q) :
    ∀ b, b ≠ b₀ → ∀ b', linkFlow x i j b b' = 0 := by
  intro b hb b'
  cases b₀ <;> cases b₁ <;> cases b <;> cases b' <;>
    simp only [linkFlow, Fintype.sum_bool, Bool.not_false, Bool.not_true] at htotal hfixed ⊢
  all_goals try contradiction
  all_goals linarith [hx.nonneg_x (i, false) (j, false), hx.nonneg_x (i, false) (j, true),
      hx.nonneg_x (i, true) (j, false), hx.nonneg_x (i, true) (j, true)]

/-- Tight columns and tight adjacent unions give the conserved Q-node flow bound. -/
theorem dpMinCost_mul_le_flow_of_tight {q : ℝ}
    {x : I × Bool → I × Bool → ℝ} (hx : feasible q x)
    (c : I × Bool → I × Bool → ℝ) (r j : I) (tail : List I)
    (hcycle : IsSeparatedCycle r (j :: tail))
    (hcolumn : ∀ i, cutWeight x (CombGap.column i) = 2 * q)
    (hpair : ∀ i k, (i, k) ∈ arcs r (j :: tail) r →
      cutWeight x (CombGap.column i ∪ CombGap.column k) = 2 * q)
    (b₀ b₁ : Bool) (hfixed : x (r, !b₀) (j, b₁) = q) :
    q * dpMinCost c r (j :: tail) ≤
      q * c (r, b₀) (r, !b₀) +
        PairFlow.flowCost c r (linkFlow x) r (j :: tail) := by
  have htotal : ∀ i k, (i, k) ∈ arcs r (j :: tail) r →
      ∑ b, ∑ b', linkFlow x i k b b' = q := by
    intro i k hik
    exact link_total_of_tight hx (hcycle.link_ne i k hik) (hcolumn i) (hcolumn k)
      (hpair i k hik)
  have hopen : (r, j) ∈ arcs r (j :: tail) r := by simp
  have hstart := entry_zero_of_fixed_total hx (htotal r j hopen) hfixed
  have htour : TSPRealTours.IsTour r (j :: tail) := by
    rcases hcycle.columnOrder with ⟨_, hnd, hall⟩
    rcases List.nodup_cons.mp hnd with ⟨hr, hl⟩
    exact ⟨hl, hr, fun v => List.mem_cons.mp (hall v)⟩
  apply PairFlow.dpMinCost_mul_le_flow c r (j :: tail) (linkFlow x) q b₀
  · exact fun i k b b' => hx.nonneg_x (i, !b) (k, b')
  · exact htotal
  · intro i k z hik hkz
    have hki : crossWeight x (CombGap.column k) (CombGap.column i) = q := by
      apply tight_crossWeight hx (columns_disjoint (hcycle.link_ne i k hik).symm)
        (hcolumn k) (hcolumn i)
      rw [union_comm]
      exact hpair i k hik
    have hkzWeight : crossWeight x (CombGap.column k) (CombGap.column z) = q :=
      tight_crossWeight hx (columns_disjoint (hcycle.link_ne k z hkz))
        (hcolumn k) (hcolumn z) (hpair k z hkz)
    exact marginal_balance_of_tight hx (hcycle.link_ne i k hik)
      (hcycle.link_ne k z hkz) (hcycle.neighbor_ne i k z hik hkz)
      (hcolumn k) hki hkzWeight
  · intro k hk b hb b'
    have heq : (r, k) = (r, j) := List.inj_on_of_nodup_map
      (arcs_nodup htour).1 hk hopen rfl
    have hkj : k = j := (Prod.mk.inj heq).2
    subst k
    exact hstart b hb b'

/-- A fixed opening link makes the exact Q-node DP a lower bound for the LP objective. -/
theorem dpMinCost_mul_le_objective_of_tight {q : ℝ}
    {x : I × Bool → I × Bool → ℝ} (hx : feasible q x)
    (c : I × Bool → I × Bool → ℝ) (hc : ∀ u v, c u v = c v u)
    (r j : I) (tail : List I) (hcycle : IsSeparatedCycle r (j :: tail))
    (hcolumn : ∀ i, cutWeight x (CombGap.column i) = 2 * q)
    (hpair : ∀ i k, (i, k) ∈ arcs r (j :: tail) r →
      cutWeight x (CombGap.column i ∪ CombGap.column k) = 2 * q)
    (b₀ b₁ : Bool) (hfixed : x (r, !b₀) (j, b₁) = q) :
    q * dpMinCost c r (j :: tail) ≤ objective c x := by
  have hflow := dpMinCost_mul_le_flow_of_tight hx c r j tail hcycle hcolumn hpair
    b₀ b₁ hfixed
  have hroot : c (r, b₀) (r, !b₀) = c (r, false) (r, true) := by
    cases b₀
    · rfl
    · exact hc (r, true) (r, false)
  calc
    q * dpMinCost c r (j :: tail) ≤
        q * c (r, b₀) (r, !b₀) +
          PairFlow.flowCost c r (linkFlow x) r (j :: tail) := hflow
    _ = objective c x := by
      rw [hroot]
      exact flowCost_eq_objective hx c hc r (j :: tail) hcycle hcolumn hpair

#print axioms link_total_of_tight
#print axioms dpMinCost_mul_le_flow_of_tight
#print axioms flowCost_eq_objective
#print axioms dpMinCost_mul_le_objective_of_tight

end PairMarginals
