import Mathlib.Data.Finset.Sort
import RootedTriples
import TreeBalance

/-!
# Binary trees from rooted triples

The function `build` uses a finite set and its `close` relation.
It gives a binary tree for each nonempty set that satisfies `RootedTriples.Laws`.
-/

namespace BuildRooted

/-- Split condition for a pair `(a, b)` on a finite set `S`. -/
abbrev IsSplit {V : Type*} [DecidableEq V]
    (close : V → V → V → Prop) [∀ x, DecidableRel (close x)]
    (S : Finset V) (a b : V) : Prop :=
  let L := RootedTriples.leftSet close S a b
  let R := S \ L
  a ≠ b ∧
  L.Nonempty ∧ R.Nonempty ∧
  (∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∀ z ∈ R, close x y z) ∧
  (∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∀ z ∈ L, close x y z)

/-- Recursive tree builder with a fuel count. -/
def buildAux {V : Type*} [LinearOrder V]
    (close : V → V → V → Prop) [∀ x, DecidableRel (close x)] :
    ℕ → Finset V → Option (TreeBalance.BinTree V)
  | 0, _ => none
  | fuel + 1, S =>
    let xs := S.sort (· ≤ ·)
    match xs with
    | [] => none
    | [v] => some (.leaf v)
    | _ :: _ :: _ =>
      match (xs.flatMap fun a => xs.map fun b => (a, b)).find? fun p =>
          decide (IsSplit close S p.1 p.2) with
      | none => none
      | some (a, b) =>
        let L := RootedTriples.leftSet close S a b
        let R := S \ L
        match buildAux close fuel L, buildAux close fuel R with
        | some tl, some tr => some (.node tl tr)
        | _, _ => none

/-- Tree builder on a finite set with fuel `S.card`. -/
def build {V : Type*} [LinearOrder V]
    (close : V → V → V → Prop) [∀ x, DecidableRel (close x)]
    (S : Finset V) : Option (TreeBalance.BinTree V) :=
  buildAux close S.card S

private lemma eq_singleton_of_sort_eq_singleton {V : Type*} [LinearOrder V]
    {S : Finset V} {v : V} (h : S.sort (· ≤ ·) = [v]) : S = {v} := by
  ext x
  rw [← Finset.mem_sort (r := (· ≤ ·)), h]
  simp

/-- Correctness theorem for `buildAux` with fuel. -/
theorem buildAux_spec {V : Type*} [LinearOrder V]
    {close : V → V → V → Prop} [∀ x, DecidableRel (close x)]
    (fuel : ℕ) {S : Finset V}
    (hS : S.Nonempty) (hfuel : S.card ≤ fuel) (hL : RootedTriples.Laws close S) :
    ∃ t : TreeBalance.BinTree V,
      buildAux close fuel S = some t ∧
      t.DisjointSubtrees ∧
      t.leaves = S ∧
      ∀ A ∈ t.subtrees, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ S, a ≠ b → c ∉ A → close a b c := by
  induction fuel generalizing S with
  | zero =>
    have hpos : 0 < S.card := Finset.card_pos.mpr hS
    omega
  | succ fuel ih =>
    unfold buildAux
    dsimp only
    cases hsort : S.sort (· ≤ ·) with
    | nil =>
      have hcard0 : S.card = 0 := by
        rw [← Finset.length_sort (r := (· ≤ ·)), hsort]
        rfl
      have hpos : 0 < S.card := Finset.card_pos.mpr hS
      omega
    | cons v₁ tl =>
      cases tl with
      | nil =>
        have hSeq : S = {v₁} := eq_singleton_of_sort_eq_singleton hsort
        refine ⟨.leaf v₁, rfl, trivial, ?_, ?_⟩
        · simp [TreeBalance.BinTree.leaves, hSeq]
        · intro A hA a ha b hb c _ hab _
          simp only [TreeBalance.BinTree.subtrees, Finset.mem_singleton] at hA
          subst hA
          simp only [Finset.mem_singleton] at ha hb
          exact absurd (ha.trans hb.symm) hab
      | cons v₂ rest =>
        have hcard2 : 2 ≤ S.card := by
          rw [← Finset.length_sort (r := (· ≤ ·)), hsort]
          simp
        set xs := v₁ :: v₂ :: rest
        set pairs := xs.flatMap fun a => xs.map fun b => (a, b)
        cases hfind : pairs.find? (fun p => decide (IsSplit close S p.1 p.2)) with
        | none =>
          exfalso
          obtain ⟨a₀, ha₀, b₀, hb₀, hab₀, hLne₀, hRne₀, hLR₀, hRL₀⟩ :=
            RootedTriples.exists_split hL hcard2
          have hmem : (a₀, b₀) ∈ pairs := by
            rw [List.mem_flatMap]
            refine ⟨a₀, ?_, ?_⟩
            · rw [← hsort, Finset.mem_sort]
              exact ha₀
            · rw [List.mem_map]
              refine ⟨b₀, ?_, rfl⟩
              rw [← hsort, Finset.mem_sort]
              exact hb₀
          have hnot := List.find?_eq_none.mp hfind (a₀, b₀) hmem
          exact hnot (decide_eq_true ⟨hab₀, hLne₀, hRne₀, hLR₀, hRL₀⟩)
        | some p =>
          rcases p with ⟨a, b⟩
          have hdec := List.find?_some hfind
          have hsplit : IsSplit close S a b := of_decide_eq_true hdec
          rcases hsplit with ⟨_, hLne, hRne, hLR, hRL⟩
          set L := RootedTriples.leftSet close S a b
          set R := S \ L
          have hLsub : L ⊆ S := Finset.filter_subset _ S
          have hRsub : R ⊆ S := Finset.sdiff_subset
          have hdisj : Disjoint L R := disjoint_sdiff_self_right
          have hunion : L ∪ R = S := Finset.union_sdiff_of_subset hLsub
          have hsum : L.card + R.card = S.card := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hLpos : 0 < L.card := Finset.card_pos.mpr hLne
          have hRpos : 0 < R.card := Finset.card_pos.mpr hRne
          have hLfuel : L.card ≤ fuel := by omega
          have hRfuel : R.card ≤ fuel := by omega
          obtain ⟨tlTree, htl_eq, htl_disj, htl_leaves, htl_close⟩ :=
            ih hLne hLfuel (hL.subset hLsub)
          obtain ⟨trTree, htr_eq, htr_disj, htr_leaves, htr_close⟩ :=
            ih hRne hRfuel (hL.subset hRsub)
          dsimp only [L, R] at htl_eq htr_eq
          simp only [xs, htl_eq, htr_eq]
          refine ⟨.node tlTree trTree, rfl, ?_, ?_, ?_⟩
          · refine ⟨?_, htl_disj, htr_disj⟩
            rw [htl_leaves, htr_leaves]
            exact hdisj
          · simp only [TreeBalance.BinTree.leaves, htl_leaves, htr_leaves, hunion]
          · intro A hA x hx y hy z hz hxy hzA
            simp only [TreeBalance.BinTree.subtrees, Finset.mem_insert, Finset.mem_union] at hA
            rcases hA with rfl | hAl | hAr
            · rw [htl_leaves, htr_leaves, hunion] at hzA
              exact absurd hz hzA
            · have hAsub : A ⊆ L := by
                rw [← htl_leaves]
                exact TreeBalance.BinTree.subset_leaves_of_mem_subtrees hAl
              rw [← hunion] at hz
              rcases Finset.mem_union.mp hz with hzL | hzR
              · exact htl_close A hAl x hx y hy z hzL hxy hzA
              · exact hLR x (hAsub hx) y (hAsub hy) hxy z hzR
            · have hAsub : A ⊆ R := by
                rw [← htr_leaves]
                exact TreeBalance.BinTree.subset_leaves_of_mem_subtrees hAr
              rw [← hunion] at hz
              rcases Finset.mem_union.mp hz with hzL | hzR
              · exact hRL x (hAsub hx) y (hAsub hy) hxy z hzL
              · exact htr_close A hAr x hx y hy z hzR hxy hzA

/-- Correctness theorem for `build`. -/
theorem build_spec {V : Type*} [LinearOrder V]
    {close : V → V → V → Prop} [∀ x, DecidableRel (close x)]
    {S : Finset V} (hS : S.Nonempty) (hL : RootedTriples.Laws close S) :
    ∃ t : TreeBalance.BinTree V,
      build close S = some t ∧
      t.DisjointSubtrees ∧
      t.leaves = S ∧
      ∀ A ∈ t.subtrees, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ S, a ≠ b → c ∉ A → close a b c :=
  buildAux_spec S.card hS (le_refl _) hL

#print axioms build
#print axioms buildAux_spec
#print axioms build_spec

end BuildRooted
