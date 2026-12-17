import TreeBalance
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort

namespace TreeBalance

open Finset

section Layers

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- These sets are complements of unions of two disjoint sides. -/
def candidates (F : Finset (Finset V)) : Finset (Finset V) :=
  ((F ×ˢ F).filter fun e => Disjoint e.1 e.2).image fun e => (e.1 ∪ e.2)ᶜ

theorem mem_candidates {F : Finset (Finset V)} {P : Finset V} :
    P ∈ candidates F ↔ IsTwoBoundary F P := by
  simp only [candidates,mem_image,mem_filter,mem_product]
  constructor
  · rintro ⟨e,⟨⟨h₁,h₂⟩,hd⟩,rfl⟩
    exact ⟨e.1,e.2,h₁,h₂,hd,rfl⟩
  · rintro ⟨A,B,hA,hB,hd,rfl⟩
    exact ⟨(A,B),⟨⟨hA,hB⟩,hd⟩,rfl⟩

/-- The candidate count is at most the square of the side count. -/
theorem candidates_card_le (F : Finset (Finset V)) :
    (candidates F).card ≤ F.card ^ 2 := by
  calc
    (candidates F).card ≤ ((F ×ˢ F).filter fun e => Disjoint e.1 e.2).card :=
      card_image_le
    _ ≤ (F ×ˢ F).card := card_filter_le _ _
    _ = F.card ^ 2 := by simp [pow_two]

/-- A layer contains the singleton candidates and the applicable binary unions. -/
def layer (F : Finset (Finset V)) : Nat → Finset (Finset V)
  | 0 => (candidates F).filter fun P => P.card = 1
  | h + 1 =>
      let prior := layer F h
      (candidates F).filter fun P =>
        P.card = 1 ∨ ∃ Q ∈ prior, Q ⊆ P ∧ P \ Q ∈ prior

omit [Fintype V] in
private theorem union_sdiff_eq {P Q : Finset V} (hQ : Q ⊆ P) :
    Q ∪ P \ Q = P := by
  ext x
  simp only [mem_union,mem_sdiff]
  tauto

omit [Fintype V] in
private theorem sdiff_eq_of_disjoint_union {P Q R : Finset V}
    (hd : Disjoint Q R) (hu : Q ∪ R = P) : P \ Q = R := by
  ext x
  simp only [mem_sdiff]
  rw [← hu]
  simp only [mem_union]
  constructor
  · rintro ⟨hq|hr,hnq⟩
    · exact absurd hq hnq
    · exact hr
  · intro hr
    exact ⟨Or.inr hr,fun hq => Finset.disjoint_left.mp hd hq hr⟩

/-- Layer membership is equivalent to a bounded binary hierarchy. -/
theorem mem_layer_iff {F : Finset (Finset V)} {h : Nat} {P : Finset V} :
    P ∈ layer F h ↔ BalHierarchy F h P := by
  induction h generalizing P with
  | zero =>
      simp only [layer,mem_filter,mem_candidates]
      constructor
      · rintro ⟨h2b,hcard⟩
        exact .leaf hcard h2b
      · intro hb
        exact ⟨hb.twoBoundary,by
          cases hb with
          | leaf hcard _ => exact hcard⟩
  | succ h ih =>
      simp only [layer,mem_filter,mem_candidates]
      constructor
      · rintro ⟨h2b,hcard|⟨Q,hQ,hQP,hR⟩⟩
        · exact .leaf hcard h2b
        · have hbQ := ih.mp hQ
          have hbR := ih.mp hR
          exact .split h2b hbQ.nonempty hbR.nonempty
            (Finset.disjoint_left.mpr fun _ hq hpq => (Finset.mem_sdiff.mp hpq).2 hq)
            (union_sdiff_eq hQP) hbQ hbR
      · intro hb
        cases hb with
        | leaf hcard h2b => exact ⟨h2b,Or.inl hcard⟩
        | @split h P Q R h2b hQ hR hd hu hbQ hbR =>
            have hQP : Q ⊆ P := by
              rw [← hu]
              exact subset_union_left
            exact ⟨h2b,Or.inr ⟨Q,ih.mpr hbQ,hQP,by
              rw [sdiff_eq_of_disjoint_union hd hu]
              exact ih.mpr hbR⟩⟩

theorem layer_subset_candidates (F : Finset (Finset V)) (h : Nat) :
    layer F h ⊆ candidates F := by
  intro P hP
  cases h with
  | zero => exact (mem_filter.mp hP).1
  | succ h => exact (mem_filter.mp hP).1

/-- Each layer has at most the square of the side count. -/
theorem layer_card_le (F : Finset (Finset V)) (h : Nat) :
    (layer F h).card ≤ F.card ^ 2 :=
  (card_le_card (layer_subset_candidates F h)).trans (candidates_card_le F)

end Layers

namespace BinTree

section Build


variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The height is zero at a leaf and one more than the larger child height at a node. -/
def height : BinTree V → Nat
  | .leaf _ => 0
  | .node l r => max l.height r.height + 1

/-- These prior-layer members are applicable child splits of `P`. -/
def splitOptions (F : Finset (Finset V)) (h : Nat) (P : Finset V) :
    Finset (Finset V) :=
  let prior := layer F h
  prior.filter fun Q => Q ⊆ P ∧ P \ Q ∈ prior

private theorem splitOptions_nonempty {F : Finset (Finset V)} {h : Nat}
    {P : Finset V} (hP : P ∈ layer F (h + 1)) (hcard : P.card ≠ 1) :
    (splitOptions F h P).Nonempty := by
  change P ∈ (candidates F).filter (fun P =>
    P.card = 1 ∨ ∃ Q ∈ layer F h, Q ⊆ P ∧ P \ Q ∈ layer F h) at hP
  rcases (mem_filter.mp hP).2 with hc|⟨Q,hQ,hsub,hR⟩
  · exact absurd hc hcard
  · refine ⟨Q,?_⟩
    exact mem_filter.mpr ⟨hQ,hsub,hR⟩

/-- This function selects the minimum applicable split key. It selects the empty set if the key set is empty. -/
def pickSplit (F : Finset (Finset V)) (h : Nat) (P : Finset V) : Finset V :=
  let keys := (splitOptions F h P).image fun Q => Q.sort (· ≤ ·)
  if hs : keys.Nonempty then
    keys.min' hs |>.toFinset
  else ∅

private theorem pickSplit_mem {F : Finset (Finset V)} {h : Nat} {P : Finset V}
    (hs : (splitOptions F h P).Nonempty) :
    pickSplit F h P ∈ splitOptions F h P := by
  let keys := (splitOptions F h P).image fun Q => Q.sort (· ≤ ·)
  have hkeys : keys.Nonempty := by
    obtain ⟨Q,hQ⟩ := hs
    exact ⟨Q.sort (· ≤ ·),mem_image.mpr ⟨Q,hQ,rfl⟩⟩
  have hmin := min'_mem keys hkeys
  obtain ⟨Q,hQ,hQeq⟩ := mem_image.mp hmin
  have hpick : pickSplit F h P = Q := by
    simp only [pickSplit,keys,dif_pos hkeys]
    rw [← hQeq]
    simp
  rw [hpick]
  exact hQ

private theorem pickSplit_data {F : Finset (Finset V)} {h : Nat} {P : Finset V}
    (hs : (splitOptions F h P).Nonempty) :
    pickSplit F h P ∈ layer F h ∧ pickSplit F h P ⊆ P ∧
      P \ pickSplit F h P ∈ layer F h := by
  exact mem_filter.mp (pickSplit_mem hs)

private theorem layer_zero_card {F : Finset (Finset V)} {P : Finset V}
    (hP : P ∈ layer F 0) : P.card = 1 := by
  exact (mem_filter.mp hP).2

private def singletonTree (P : Finset V) (hcard : P.card = 1) : BinTree V :=
  .leaf (P.min' (Finset.card_pos.mp (by omega)))

omit [Fintype V] in
private theorem singletonTree_leaves (P : Finset V) (hcard : P.card = 1) :
    (singletonTree P hcard).leaves = P := by
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hcard
  simp [singletonTree,leaves]

/-- This function assembles a tree from an applicable layer member. -/
def build (F : Finset (Finset V)) :
    (h : Nat) → (P : Finset V) → P ∈ layer F h → BinTree V
  | 0,P,hP => singletonTree P (layer_zero_card hP)
  | h + 1,P,hP =>
      if hcard : P.card = 1 then singletonTree P hcard
      else
        let Q := pickSplit F h P
        let hs := splitOptions_nonempty hP hcard
        let hd := pickSplit_data hs
        .node (build F h Q hd.1) (build F h (P \ Q) hd.2.2)

/-- A build result has the necessary leaves, clusters, and height. -/
def BuildSpec (F : Finset (Finset V)) (P : Finset V) (h : Nat)
    (t : BinTree V) : Prop :=
  t.DisjointSubtrees ∧ t.leaves = P ∧
    (∀ Q ∈ t.subtrees, IsTwoBoundary F Q) ∧ t.height ≤ h

theorem BuildSpec.mono {F : Finset (Finset V)} {P : Finset V} {h₁ h₂ : Nat}
    {t : BinTree V} (hs : BuildSpec F P h₁ t) (hle : h₁ ≤ h₂) :
    BuildSpec F P h₂ t := by
  exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.trans hle⟩

private theorem singletonTree_spec {F : Finset (Finset V)} {P : Finset V}
    (hcard : P.card = 1) (h2b : IsTwoBoundary F P) :
    BuildSpec F P 0 (singletonTree P hcard) := by
  refine ⟨by simp [singletonTree,DisjointSubtrees],singletonTree_leaves P hcard,?_,by
    simp [singletonTree,height]⟩
  intro Q hQ
  have hQP : Q = (singletonTree P hcard).leaves := by
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hcard
    simpa [singletonTree,subtrees,leaves] using hQ
  rw [hQP,singletonTree_leaves]
  exact h2b

private theorem node_spec {F : Finset (Finset V)} {P Q R : Finset V} {h : Nat}
    {l r : BinTree V} (hl : BuildSpec F Q h l) (hr : BuildSpec F R h r)
    (hd : Disjoint Q R) (hu : Q ∪ R = P) (h2b : IsTwoBoundary F P) :
    BuildSpec F P (h + 1) (.node l r) := by
  rcases hl with ⟨hdl,hleavesl,hsubsl,hhl⟩
  rcases hr with ⟨hdr,hleavesr,hsubsr,hhr⟩
  refine ⟨?_,?_,?_,?_⟩
  · simp only [DisjointSubtrees]
    rw [hleavesl,hleavesr]
    exact ⟨hd,hdl,hdr⟩
  · simp only [leaves]
    rw [hleavesl,hleavesr,hu]
  · intro S hS
    simp only [subtrees,mem_insert,mem_union] at hS
    rcases hS with hS|hS|hS
    · rw [hS,hleavesl,hleavesr,hu]
      exact h2b
    · exact hsubsl S hS
    · exact hsubsr S hS
  · simp only [height]
    exact Nat.add_le_add_right (max_le hhl hhr) 1

/-- Each tree from a valid layer member satisfies the cluster and height bounds. -/
theorem build_spec (F : Finset (Finset V)) {h : Nat} {P : Finset V}
    (hP : P ∈ layer F h) : BuildSpec F P h (build F h P hP) := by
  induction h generalizing P with
  | zero =>
      exact singletonTree_spec (layer_zero_card hP) (mem_layer_iff.mp hP).twoBoundary
  | succ h ih =>
      by_cases hcard : P.card = 1
      · have hs := singletonTree_spec hcard (mem_layer_iff.mp hP).twoBoundary
        simpa only [build,dif_pos hcard] using hs.mono (Nat.zero_le (h + 1))
      · let hs := splitOptions_nonempty hP hcard
        let hd := pickSplit_data hs
        let Q := pickSplit F h P
        have hl := ih hd.1
        have hr := ih hd.2.2
        have hdisj : Disjoint Q (P \ Q) :=
          Finset.disjoint_left.mpr fun _ hq hpq => (Finset.mem_sdiff.mp hpq).2 hq
        have hunion : Q ∪ P \ Q = P := union_sdiff_eq hd.2.1
        have hn := node_spec hl hr hdisj hunion (mem_layer_iff.mp hP).twoBoundary
        simpa only [build,dif_neg hcard,hs,hd,Q] using hn

/-- This function assembles a balanced root tree from a binary leaf tree. -/
def buildRoot (t : BinTree V) (ht : t.DisjointSubtrees)
    (hcov : t.leaves = Finset.univ) (L : Nat)
    (hcard : Fintype.card V ≤ 2 ^ L) : BinTree V :=
  let hb := TreeBalance.BinTree.rebalance_root t ht hcov L hcard
  let hm := mem_layer_iff.mpr hb
  build t.sides (3 * L) Finset.univ hm

/-- The new tree covers the cities and has height at most `3 * L`. -/
theorem buildRoot_spec (t : BinTree V) (ht : t.DisjointSubtrees)
    (hcov : t.leaves = Finset.univ) (L : Nat)
    (hcard : Fintype.card V ≤ 2 ^ L) :
    BuildSpec t.sides Finset.univ (3 * L) (buildRoot t ht hcov L hcard) := by
  let hb := TreeBalance.BinTree.rebalance_root t ht hcov L hcard
  let hm := mem_layer_iff.mpr hb
  exact build_spec t.sides hm

end Build

end BinTree

#print axioms candidates_card_le
#print axioms mem_layer_iff
#print axioms layer_card_le
#print axioms BinTree.build_spec
#print axioms BinTree.buildRoot_spec

end TreeBalance
