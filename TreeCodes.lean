import EndpointNames
import TreeBalance

namespace TreeBalance
namespace BinTree
open Finset TourDecomposition

variable {V : Type*} [DecidableEq V]

/-- This condition holds when a tree fits in the specified height. -/
def Fits : BinTree V → ℕ → Prop
  | .leaf _, _ => True
  | .node _ _, 0 => False
  | .node l r, h + 1 => l.Fits h ∧ r.Fits h

/-- Give each leaf a binary code for the specified height. -/
def code : BinTree V → ℕ → V → ℕ
  | .leaf _, _, _ => 0
  | .node _ _, 0, _ => 0
  | .node l r, h + 1, x =>
      if x ∈ l.leaves then l.code h x else r.code h x + 2^h

@[simp] theorem code_leaf (v x : V) (H : ℕ) : (BinTree.leaf v).code H x = 0 := by
  cases H <;> rfl

@[simp] theorem code_node_succ (l r : BinTree V) (h : ℕ) (x : V) :
    (BinTree.node l r).code (h+1) x =
      if x ∈ l.leaves then l.code h x else r.code h x + 2^h := rfl

/-- Select the prefix cell that contains a leaf. -/
def prefixCell (t : BinTree V) (H d : ℕ) (z : V) : Finset V :=
  t.leaves.filter fun x => block (t.code H) H d x = block (t.code H) H d z

theorem code_lt {t : BinTree V} {H : ℕ} (hf : t.Fits H) {x : V}
    (hx : x ∈ t.leaves) : t.code H x < 2^H := by
  induction t generalizing H with
  | leaf v => simp [code]
  | node l r ihl ihr =>
    cases H with
    | zero => simp [Fits] at hf
    | succ h =>
      obtain ⟨hfl,hfr⟩ := hf
      simp only [leaves,mem_union] at hx
      by_cases hxl : x ∈ l.leaves
      · have hc := ihl hfl hxl
        rw [code,if_pos hxl,pow_succ]
        omega
      · have hxr := hx.resolve_left hxl
        have hc := ihr hfr hxr
        rw [code,if_neg hxl,pow_succ]
        omega

theorem code_injective {t : BinTree V} {H : ℕ} (ht : t.DisjointSubtrees)
    (hf : t.Fits H) : Set.InjOn (t.code H) t.leaves := by
  induction t generalizing H with
  | leaf v =>
    intro x hx y hy _
    have hx' : x = v := by simpa [leaves] using hx
    have hy' : y = v := by simpa [leaves] using hy
    exact hx'.trans hy'.symm
  | node l r ihl ihr =>
    cases H with
    | zero => simp [Fits] at hf
    | succ h =>
      obtain ⟨hdisj,htl,htr⟩ := ht
      obtain ⟨hfl,hfr⟩ := hf
      intro x hx y hy heq
      change x ∈ l.leaves ∪ r.leaves at hx
      change y ∈ l.leaves ∪ r.leaves at hy
      rw [mem_union] at hx hy
      rcases hx with hxl|hxr <;> rcases hy with hyl|hyr
      · simp only [code_node_succ,if_pos hxl,if_pos hyl] at heq
        exact ihl htl hfl hxl hyl heq
      · have hnyl : y ∉ l.leaves := fun h => Finset.disjoint_left.mp hdisj h hyr
        simp only [code_node_succ,if_pos hxl,if_neg hnyl] at heq
        have hxlt := code_lt hfl hxl
        have hylt := code_lt hfr hyr
        omega
      · have hnxl : x ∉ l.leaves := fun h => Finset.disjoint_left.mp hdisj h hxr
        simp only [code_node_succ,if_neg hnxl,if_pos hyl] at heq
        have hxlt := code_lt hfr hxr
        have hylt := code_lt hfl hyl
        omega
      · have hnxl : x ∉ l.leaves := fun h => Finset.disjoint_left.mp hdisj h hxr
        have hnyl : y ∉ l.leaves := fun h => Finset.disjoint_left.mp hdisj h hyr
        simp only [code_node_succ,if_neg hnxl,if_neg hnyl] at heq
        exact ihr htr hfr hxr hyr (Nat.add_right_cancel heq)

private theorem block_lt {t : BinTree V} {H d : ℕ} (hf : t.Fits H)
    (hd : d ≤ H) {x : V} (hx : x ∈ t.leaves) :
    block (t.code H) H d x < 2^d := by
  unfold block
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(H-d))).mpr
  rw [← pow_add,Nat.add_sub_of_le hd]
  exact code_lt hf hx

private theorem node_cell_left {l r : BinTree V} {h d : ℕ}
    (hd : d ≤ h) (hdisj : Disjoint l.leaves r.leaves)
    (hfl : l.Fits h) (hfr : r.Fits h) {z : V} (hz : z ∈ l.leaves) :
    prefixCell (.node l r) (h+1) (d+1) z = prefixCell l h d z := by
  ext x
  simp only [prefixCell,leaves,mem_filter,mem_union]
  constructor
  · rintro ⟨hxl|hxr,heq⟩
    · refine ⟨hxl,?_⟩
      simpa only [block,code_node_succ,if_pos hxl,if_pos hz,
        Nat.add_sub_add_right] using heq
    · have hnxl : x ∉ l.leaves := fun h => Finset.disjoint_left.mp hdisj h hxr
      simp only [block,code_node_succ,if_neg hnxl,if_pos hz,Nat.add_sub_add_right] at heq
      have hxlt := block_lt hfr hd hxr
      have hzlt := block_lt hfl hd hz
      unfold block at hxlt hzlt
      rw [show 2^h = 2^d * 2^(h-d) by rw [← pow_add,Nat.add_sub_of_le hd],
        Nat.add_mul_div_right _ _ (by positivity : 0 < 2^(h-d))] at heq
      exfalso
      apply Nat.not_le_of_lt hzlt
      rw [← heq]
      exact Nat.le_add_left _ _
  · rintro ⟨hxl,heq⟩
    refine ⟨Or.inl hxl,?_⟩
    simpa only [block,code_node_succ,if_pos hxl,if_pos hz,
      Nat.add_sub_add_right] using heq

private theorem node_cell_right {l r : BinTree V} {h d : ℕ}
    (hd : d ≤ h) (hdisj : Disjoint l.leaves r.leaves)
    (hfl : l.Fits h) (hfr : r.Fits h) {z : V} (hz : z ∈ r.leaves) :
    prefixCell (.node l r) (h+1) (d+1) z = prefixCell r h d z := by
  have hnzl : z ∉ l.leaves := fun h => Finset.disjoint_left.mp hdisj h hz
  ext x
  simp only [prefixCell,leaves,mem_filter,mem_union]
  constructor
  · rintro ⟨hxl|hxr,heq⟩
    · simp only [block,code_node_succ,if_pos hxl,if_neg hnzl,Nat.add_sub_add_right] at heq
      have hxlt := block_lt hfl hd hxl
      have hzlt := block_lt hfr hd hz
      unfold block at hxlt hzlt
      rw [show 2^h = 2^d * 2^(h-d) by rw [← pow_add,Nat.add_sub_of_le hd],
        Nat.add_mul_div_right _ _ (by positivity : 0 < 2^(h-d))] at heq
      exfalso
      apply Nat.not_le_of_lt hxlt
      rw [heq]
      exact Nat.le_add_left _ _
    · have hnxl : x ∉ l.leaves := fun h => Finset.disjoint_left.mp hdisj h hxr
      refine ⟨hxr,?_⟩
      simp only [block,code_node_succ,if_neg hnxl,if_neg hnzl,Nat.add_sub_add_right] at heq
      rw [show 2^h = 2^d * 2^(h-d) by rw [← pow_add,Nat.add_sub_of_le hd],
        Nat.add_mul_div_right _ _ (by positivity : 0 < 2^(h-d)),
        Nat.add_mul_div_right _ _ (by positivity : 0 < 2^(h-d))] at heq
      exact Nat.add_right_cancel heq
  · rintro ⟨hxr,heq⟩
    have hnxl : x ∉ l.leaves := fun h => Finset.disjoint_left.mp hdisj h hxr
    refine ⟨Or.inr hxr,?_⟩
    simp only [block,code_node_succ,if_neg hnxl,if_neg hnzl,Nat.add_sub_add_right]
    rw [show 2^h = 2^d * 2^(h-d) by rw [← pow_add,Nat.add_sub_of_le hd],
      Nat.add_mul_div_right _ _ (by positivity : 0 < 2^(h-d)),
      Nat.add_mul_div_right _ _ (by positivity : 0 < 2^(h-d))]
    exact congrArg (fun q => q + 2^d) heq

private theorem prefixCell_zero {t : BinTree V} {H : ℕ} (hf : t.Fits H) {z : V}
    (hz : z ∈ t.leaves) : prefixCell t H 0 z = t.leaves := by
  apply filter_true_of_mem
  intro x hx
  unfold block
  rw [Nat.sub_zero,Nat.div_eq_of_lt (code_lt hf hx),Nat.div_eq_of_lt (code_lt hf hz)]

theorem prefixCell_mem_subtrees {t : BinTree V} (ht : t.DisjointSubtrees)
    {H : ℕ} (hf : t.Fits H) {d : ℕ} (hd : d ≤ H) {z : V} (hz : z ∈ t.leaves) :
    prefixCell t H d z ∈ t.subtrees := by
  induction t generalizing H d z with
  | leaf v => simp [prefixCell,leaves,subtrees,code,block]
  | node l r ihl ihr =>
    cases H with
    | zero => simp [Fits] at hf
    | succ h =>
      obtain ⟨hdisj,htl,htr⟩ := ht
      obtain ⟨hfl,hfr⟩ := hf
      cases d with
      | zero =>
        have hfit : (BinTree.node l r).Fits (h+1) := by simp [Fits,hfl,hfr]
        rw [prefixCell_zero hfit hz]
        exact leaves_mem_subtrees _
      | succ d =>
        have hd' : d ≤ h := Nat.le_of_succ_le_succ hd
        simp only [leaves,mem_union] at hz
        rcases hz with hzl|hzr
        · rw [node_cell_left hd' hdisj hfl hfr hzl]
          simp [subtrees,ihl htl hfl hd' hzl]
        · rw [node_cell_right hd' hdisj hfl hfr hzr]
          simp [subtrees,ihr htr hfr hd' hzr]

theorem subtree_eq_prefixCell {t : BinTree V} (ht : t.DisjointSubtrees)
    {H : ℕ} (hf : t.Fits H) {P : Finset V} (hP : P ∈ t.subtrees) :
    ∃ d ≤ H, ∀ z ∈ P, P = prefixCell t H d z := by
  induction t generalizing H P with
  | leaf v =>
    simp only [subtrees,mem_singleton] at hP
    subst P
    exact ⟨0,Nat.zero_le _,fun z hz => by simp [prefixCell,leaves,code,block]⟩
  | node l r ihl ihr =>
    cases H with
    | zero => simp [Fits] at hf
    | succ h =>
      obtain ⟨hdisj,htl,htr⟩ := ht
      obtain ⟨hfl,hfr⟩ := hf
      simp only [subtrees,mem_insert,mem_union] at hP
      rcases hP with hroot|hPl|hPr
      · subst P
        refine ⟨0,Nat.zero_le _,fun z hz => ?_⟩
        have hfit : (BinTree.node l r).Fits (h+1) := by simp [Fits,hfl,hfr]
        exact (prefixCell_zero hfit hz).symm
      · obtain ⟨d,hd,hcell⟩ := ihl htl hfl hPl
        refine ⟨d+1,Nat.succ_le_succ hd,fun z hz => ?_⟩
        have hzl : z ∈ l.leaves := subset_leaves_of_mem_subtrees hPl hz
        rw [node_cell_left hd hdisj hfl hfr hzl]
        exact hcell z hz
      · obtain ⟨d,hd,hcell⟩ := ihr htr hfr hPr
        refine ⟨d+1,Nat.succ_le_succ hd,fun z hz => ?_⟩
        have hzr : z ∈ r.leaves := subset_leaves_of_mem_subtrees hPr hz
        rw [node_cell_right hd hdisj hfl hfr hzr]
        exact hcell z hz

#print axioms code_lt
#print axioms code_injective
#print axioms prefixCell_mem_subtrees
#print axioms subtree_eq_prefixCell

end BinTree
end TreeBalance
