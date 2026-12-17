import QuartetRadius

namespace TourDecomposition.Quartet
open Finset TreeBalance

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- One quartet split wins by more than four error units. -/
def WinsMargin (q : V → V → ℚ) (ε : ℚ) (a b c d : V) : Prop :=
  q a b + q c d + 4 * ε < q a c + q b d ∧
  q a b + q c d + 4 * ε < q a d + q b c

/-- Each strict clean quartet winner has the necessary perturbation margin. -/
def QuartetMargin (q : V → V → ℚ) (S : Finset V) (ε : ℚ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    Wins q a b c d → WinsMargin q ε a b c d

/-- A strict tree exists for these clean costs. -/
def HasStrictTree (q : V → V → ℚ) (S : Finset V) : Prop :=
  ∃ t : BinTree V, t.DisjointSubtrees ∧ t.leaves = univ ∧
    ∀ A ∈ t.sides, StrictOn q S A

/-- A small margin permits an exact tie. In the perturbed table no tree is strict. -/
private theorem no_tree_of_close_runner_up {q : V → V → ℚ} {S : Finset V} {ε : ℚ}
    (hq : ∀ u v, q u v = q v u)
    {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hw : Wins q a b c d)
    (hclose : ¬ WinsMargin q ε a b c d) :
    ∃ c' : V → V → ℚ, (∀ u v, c' u v = c' v u) ∧ Within q c' S ε ∧
      ¬ HasStrictTree c' S := by
  let α := q a b + q c d
  let β := q a c + q b d
  let γ := q a d + q b c
  let z := (min β γ - α) / 4
  have hα : α < min β γ := lt_min hw.1 hw.2
  have hm : min β γ ≤ α + 4 * ε := le_of_not_gt fun h => hclose (lt_min_iff.mp h)
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hα.le) (by norm_num)
  have hzε : z ≤ ε := (div_le_iff₀ (by norm_num : (0:ℚ) < 4)).mpr
    (sub_le_iff_le_add'.mpr (by rwa [mul_comm ε]))
  let A : Finset V := {a,b}
  let c' := fun i j => q i j + if (i ∈ A ↔ j ∈ A) then z else -z
  have hs : ∀ i j, c' i j = c' j i := by
    intro i j
    unfold c'
    simp only [hq i j,iff_comm (a := i ∈ A) (b := j ∈ A)]
  have hin : Within q c' S ε := by
    intro i _ j _ _
    unfold c'
    split <;> simp [abs_of_nonneg hz0,hzε]
  refine ⟨c',hs,hin,?_⟩
  rintro ⟨t,ht,hl,hstrict⟩
  have htie : c' a b + c' c d = min (c' a c + c' b d) (c' a d + c' b c) := by
    have hca : c ∉ A := by simp [A,hac.symm,hbc.symm]
    have hda : d ∉ A := by simp [A,had.symm,hbd.symm]
    have haa : a ∈ A := by simp [A]
    have hba : b ∈ A := by simp [A]
    simp only [c',if_pos (iff_of_true haa hba),if_pos (iff_of_false hca hda),
      if_neg (fun h => hca (h.mp haa) : ¬ (a ∈ A ↔ c ∈ A)),
      if_neg (fun h => hda (h.mp hba) : ¬ (b ∈ A ↔ d ∈ A)),
      if_neg (fun h => hda (h.mp haa) : ¬ (a ∈ A ↔ d ∈ A)),
      if_neg (fun h => hca (h.mp hba) : ¬ (b ∈ A ↔ c ∈ A))]
    rw [add_add_add_comm (q a c),add_add_add_comm (q a d),min_add_add_right]
    change _ = min β γ + _
    unfold z α
    ring
  have hg := (good_of_tree hs ht hl hstrict).laws hd
  rcases hg.total (mem_erase.mpr ⟨had,ha⟩) (mem_erase.mpr ⟨hbd,hb⟩)
      (mem_erase.mpr ⟨hcd,hc⟩) hab hac hbc with h|h|h
  · exact (lt_irrefl _) (htie ▸ lt_min h.1 h.2)
  · exact (not_lt_of_ge (htie.trans_le (min_le_left _ _))) h.1
  · have h' := h.1
    rw [hs b a,add_comm (c' b c)] at h'
    exact (not_lt_of_ge (htie.trans_le (min_le_right _ _))) h'

private theorem quartetMargin_of_perturbation_trees {q : V → V → ℚ}
    {S : Finset V} {ε : ℚ} (hq : ∀ u v, q u v = q v u)
    (h : ∀ c : V → V → ℚ, (∀ u v, c u v = c v u) → Within q c S ε →
      HasStrictTree c S) : QuartetMargin q S ε := by
  intro a ha b hb c hc d hd hab hac had hbc hbd hcd hw
  by_contra hm
  obtain ⟨c',hs,hwc,hn⟩ := no_tree_of_close_runner_up hq ha hb hc hd
    hab hac had hbc hbd hcd hw hm
  exact hn (h c' hs hwc)

theorem margins_of_quartetMargin {q : V → V → ℚ} {S : Finset V}
    {t : BinTree V} {ε : ℚ} (hq : ∀ u v, q u v = q v u)
    (hstrict : ∀ A ∈ t.sides, StrictOn q S A) (hm : QuartetMargin q S ε) :
    ∀ A ∈ t.sides, MarginOn q S A ε := by
  intro A hA u v x y hu hv hx hy huA hxA hvA hyA hux hvy
  have huv : u ≠ v := fun h => huA (h ▸ hvA)
  have huy : u ≠ y := fun h => huA (h ▸ hyA)
  have hxv : x ≠ v := fun h => hxA (h ▸ hvA)
  have hxy : x ≠ y := fun h => hxA (h ▸ hyA)
  have hcomp := strictOn_compl hq (hstrict A hA)
  have hw := wins_of_strict hq hcomp hu hx hv hy
    (by simpa using huA) (by simpa using hxA) (by simpa using hvA) (by simpa using hyA)
    hux hvy
  exact (hm u hu x hx v hv y hy hux huv huy hxv hxy hvy) hw |>.1

/-- If each perturbation has a strict tree, each initial strict tree works for all perturbations. -/
theorem every_strict_tree_is_uniform {q : V → V → ℚ} {S : Finset V} {ε : ℚ}
    (hq : ∀ u v, q u v = q v u) (hε : 0 ≤ ε)
    (h : ∀ c : V → V → ℚ, (∀ u v, c u v = c v u) → Within q c S ε →
      HasStrictTree c S) {t : BinTree V} (_ht : t.DisjointSubtrees)
    (_hleaves : t.leaves = univ) (hstrict : ∀ A ∈ t.sides, StrictOn q S A) :
    ∀ c : V → V → ℚ, (∀ u v, c u v = c v u) → Within q c S ε →
      ∀ A ∈ t.sides, StrictOn c S A := by
  have hm := margins_of_quartetMargin hq hstrict
    (quartetMargin_of_perturbation_trees hq h)
  exact (robust_sides_iff_margin_sides hq hε).mpr hm

/-- If each perturbation has its own tree, one tree works for all perturbations. -/
theorem perturbation_trees_iff_uniform {q : V → V → ℚ} {S : Finset V} {ε : ℚ}
    (hq : ∀ u v, q u v = q v u) (hε : 0 ≤ ε) :
    (∀ c : V → V → ℚ, (∀ u v, c u v = c v u) → Within q c S ε →
      HasStrictTree c S) ↔
    ∃ t : BinTree V, t.DisjointSubtrees ∧ t.leaves = univ ∧
      ∀ c : V → V → ℚ, (∀ u v, c u v = c v u) → Within q c S ε →
        ∀ A ∈ t.sides, StrictOn c S A := by
  constructor
  · intro h
    have hqWithin : Within q q S ε := by
      intro u _ v _ _
      simp [hε]
    obtain ⟨t,ht,hleaves,hstrict⟩ := h q hq hqWithin
    exact ⟨t,ht,hleaves,every_strict_tree_is_uniform hq hε h ht hleaves hstrict⟩
  · rintro ⟨t,ht,hleaves,h⟩ c hc hw
    exact ⟨t,ht,hleaves,h c hc hw⟩

/-- These local tests characterize one strict tree for all perturbations. -/
theorem uniform_tree_iff_good_quartetMargin (q : V → V → ℚ)
    (hq : ∀ u v, q u v = q v u) (S : Finset V) (ε : ℚ) (hε : 0 ≤ ε) (r : V) :
    (∃ t : BinTree V, t.DisjointSubtrees ∧ t.leaves = univ ∧
      ∀ c : V → V → ℚ, (∀ u v, c u v = c v u) → Within q c S ε →
        ∀ A ∈ t.sides, StrictOn c S A) ↔
    Good q S ∧ QuartetMargin q S ε := by
  constructor
  · rintro ⟨t,ht,hleaves,h⟩
    have hqWithin : Within q q S ε := by
      intro u _ v _ _
      simp [hε]
    have hstrict := h q hq hqWithin
    refine ⟨good_of_tree hq ht hleaves hstrict,?_⟩
    apply quartetMargin_of_perturbation_trees hq
    intro c hc hw
    exact ⟨t,ht,hleaves,h c hc hw⟩
  · rintro ⟨hgood,hm⟩
    obtain ⟨ht,hleaves,hstrict⟩ := hgood.tree_spec hq r
    refine ⟨tree q S r,ht,hleaves,?_⟩
    exact (robust_sides_iff_margin_sides hq hε).mpr
      (margins_of_quartetMargin hq hstrict hm)

#print axioms every_strict_tree_is_uniform
#print axioms perturbation_trees_iff_uniform
#print axioms uniform_tree_iff_good_quartetMargin
end TourDecomposition.Quartet
