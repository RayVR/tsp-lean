import BalancedBuild
import TreeCodes
import BoundaryLists
import HierarchyKeys
import Mathlib.Data.Nat.Log

namespace TourDecomposition
open TreeBalance Finset SelectedCutTours TSPRealTours

section Names
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each row gives one set of endpoint names. The order in a row
does not change these sets. -/
def namePairs (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V) (L K b : ℕ) (z : V) :=
  (keys a H D L K b z).image fun q => (univ.image q.2.1, univ.image q.2.2)

theorem namePairs_width (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V) (L K b : ℕ)
    (z : V) {p : Finset V × Finset V} (hp : p ∈ namePairs a H D L K b z) :
    p.1.card ≤ K+b ∧ p.2.card ≤ K+b := by
  obtain ⟨⟨w,u,v⟩,hw,rfl⟩ := mem_image.mp hp
  have h : w ≤ K + b := Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hw).1)
  exact ⟨card_image_le.trans (by simpa),card_image_le.trans (by simpa)⟩

omit [Fintype V] in
private theorem image_enum (s : Finset (V × V)) (f : V × V → V)
    {w : ℕ} (g : Fin w ≃ ↥s) :
    univ.image (fun i => f (g i).val) = s.image f := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_,(g i).property,rfl⟩
  · intro hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨g.symm ⟨e,he⟩,mem_univ _,by simp⟩

/-- A bound on clean entries gives a representation of each pair of port sets. -/
theorem entry_names (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V)
    (ha : ∀ x, a x < 2^H) {K : ℕ} (hD : ∀ d j, (D d j).card ≤ K)
    (L : ℕ) (z r : V) (l : List V) (ht : IsTour r l) {d b : ℕ} (hd : d ≤ H)
    (hc : ∀ t i, i ≤ H → (clean a H D z t r l i).card ≤ b) :
    ((entries (side a H z true d) r l).image (arcName a H D),
      (entries (side a H z false d) r l).image (arcName a H D)) ∈ namePairs a H D L K b z := by
  obtain ⟨w,⟨f⟩,⟨g⟩,he⟩ := covers_pairings a H D ha hD L z r l ht hd hc
  let F := arcName a H D
  let q : Σ w : ℕ, (Fin w → V) × (Fin w → V) :=
    ⟨w, fun i => F (f i).val, fun i => F (g i).val⟩
  unfold namePairs
  refine mem_image.mpr ⟨q,(he f g).2.2,?_⟩
  exact Prod.ext (image_enum _ F f) (image_enum _ F g)

end Names

theorem fits_of_height {V : Type*} {t : BinTree V} {h : ℕ} (hh : t.height ≤ h) : t.Fits h := by
  induction t generalizing h with
  | leaf v => exact trivial
  | node l r il ir =>
    cases h with
    | zero => simp [BinTree.height] at hh
    | succ h =>
      rw [BinTree.height,Nat.succ_le_succ_iff,max_le_iff] at hh
      exact ⟨il hh.1,ir hh.2⟩

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Each nonempty prefix class of the computed tree has two exterior sides. -/
theorem address_hierarchy {F : Finset (Finset V)} {P : Finset V} {h : ℕ}
    (ht : BalHierarchy F h P) :
    ∃ a : V → ℕ, Set.InjOn a P ∧ (∀ x ∈ P, a x < 2^h) ∧ ∀ d ≤ h, ∀ z ∈ P,
      IsTwoBoundary F (P.filter fun x => block a h d x = block a h d z) := by
  let t := BinTree.build F h P (mem_layer_iff.mpr ht)
  obtain ⟨hd,hu,hp,hh⟩ := BinTree.build_spec F (mem_layer_iff.mpr ht)
  have hf : t.Fits h := fits_of_height hh
  refine ⟨t.code h,?_⟩
  rw [← hu]
  exact ⟨BinTree.code_injective hd hf, fun _ hx => BinTree.code_lt hf hx,
    fun _ he _ hz => hp _ (BinTree.prefixCell_mem_subtrees hd hf he hz)⟩

private theorem compatible_sets (S : SplitSystem V) (P : Finset V) (hP : P ∈ S.sides)
    (Q : Finset V) (hQ : Q ∈ S.sides) (a b x y : V)
    (ha : decide (a ∈ P) = false) (hx : decide (x ∈ P) = false)
    (hb : decide (b ∈ P) = true) (hy : decide (y ∈ P) = true) :
    decide (a ∈ Q) = decide (x ∈ Q) ∨ decide (b ∈ Q) = decide (y ∈ Q) := by
  simp at ha hx hb hy
  rcases S.compatible P hP Q hQ with hp|hq|h|h
  · exact .inr (by simp [hp hb,hp hy])
  · have h₁ : a ∉ Q := fun h' => ha (hq h')
    have h₂ : x ∉ Q := fun h' => hx (hq h')
    exact .inl (by simp [h₁,h₂])
  · exact .inr (by simp [disjoint_left.mp h hb,disjoint_left.mp h hy])
  · have h' (v : V) (hv : v ∉ P) : v ∈ Q :=
      (mem_union.mp (show v ∈ P ∪ Q by rw [h]; simp)).resolve_left hv
    exact .inl (by simp [h' a ha,h' x hx])

/-- Each symmetric cost table with weak exchange inequalities has one
optimum that meets all prefix bounds. -/
theorem coded_optimum (S : BinarySplitSystem V) (B : Finset V → Finset V)
    (a : V → ℕ) (H : ℕ)
    (hp : ∀ d ≤ H, ∀ z : V,
      IsTwoBoundary S.sides (univ.filter fun x => block a H d x = block a H d z))
    (c : V → V → ℝ) (r : V) (hs : ∀ u v, c u v = c v u)
    (hg : ∀ P ∈ S.sides, ∀ u v x y, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
      u ∉ B P → v ∉ B P → x ∉ B P → y ∉ B P →
      u ≠ x → v ≠ y → c u x + c v y ≤ c u v + c x y) :
    ∃ l, IsTour r l ∧ (∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) ∧
      ∀ z t d, d ≤ H → (clean a H (cellList S.sides B a H) z t r l d).card ≤ 2 := by
  let s := fun (P : Finset V) (v : V) => decide (v ∈ P)
  obtain ⟨l,ht,ho,hc⟩ := simultaneous_weak_cuts c hs s S.sides B r
    (compatible_sets S.toSplitSystem) (by
      intro P hP u v x y hu hx hv hy
      simp [s] at hu hx hv hy
      exact hg P hP u v x y hu hx hv hy)
  refine ⟨l,ht,ho,cellList_clean _ _ _ _ hp r l ?_⟩
  intro P hP t
  cases t
  · have he : (fun v => if v ∈ P then false else !false) = (s P)ᶜ := by
      funext v; by_cases hv : v ∈ P <;> simp [s,hv]
    rw [he]
    exact (hc P hP).2.1
  · have he : (fun v => if v ∈ P then true else !true) = s P := by
      funext v; by_cases hv : v ∈ P <;> simp [s,hv]
    rw [he]
    exact (hc P hP).1

/-- The balanced tree and its dirty sets are independent of the costs.
With weak margins, one optimum satisfies all the new cut bounds. -/
theorem balanced_optimum (S : BinarySplitSystem V) (B : Finset V → Finset V)
    {k : ℕ} (hk : ∀ P ∈ S.sides, (B P).card ≤ k)
    (L : ℕ) (hn : Fintype.card V ≤ 2^L) (hne : Nonempty V) :
    ∃ (a : V → ℕ) (D : ℕ → ℕ → Finset V),
      Function.Injective a ∧ (∀ x, a x < 2^(3*L)) ∧ (∀ d j, (D d j).card ≤ 2*k) ∧
      ∀ (c : V → V → ℝ) (r : V), (∀ u v, c u v = c v u) →
      (∀ P ∈ S.sides, ∀ u v x y, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
        u ∉ B P → v ∉ B P → x ∉ B P → y ∉ B P →
        u ≠ x → v ≠ y → c u x + c v y ≤ c u v + c x y) →
      ∃ l, IsTour r l ∧ (∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) ∧
      ∀ z t d, d ≤ 3*L → (clean a (3*L) D z t r l d).card ≤ 2 := by
  obtain ⟨a,hinj,ha,hp⟩ := address_hierarchy (rebalance_root S L hne hn)
  exact ⟨a,cellList S.sides B a (3*L),fun u v h => hinj (mem_univ u) (mem_univ v) h,
    fun x => ha x (mem_univ x),fun _ _ => boundaryList_size _ _ hk _,
    coded_optimum S B a (3*L) (fun d hd z => hp d hd z (mem_univ z))⟩

/-- For each binary tree, one optimum uses only the specified endpoint sets.
The exponent of the city count is independent of the local exception bound. -/
theorem bounded_endpoints (T : BinTree V) (hT : T.DisjointSubtrees) (hu : T.leaves = univ)
    (B : Finset V → Finset V) {k : ℕ} (hk : ∀ P ∈ T.sides, (B P).card ≤ k) :
    ∃ L : ℕ, Fintype.card V ≤ 2^L ∧ 2^L ≤ 2 * Fintype.card V ∧
    let H := 3*L
    ∃ (a : V → ℕ) (D : ℕ → ℕ → Finset V),
      Function.Injective a ∧ (∀ x, a x < 2^H) ∧ (∀ d j, (D d j).card ≤ 2*k) ∧
      (∀ z : V, (namePairs a H D L (2*k) 2 z).card ≤
        (2*k+2+1) * ((2 * Fintype.card V)^(8*2+1) *
          (24*(2*k+1))^(2*k+2) * (2*k+2).factorial)^2) ∧
      ∀ (c : V → V → ℝ) (r : V), (∀ u v, c u v = c v u) →
      (∀ P ∈ T.sides, ∀ u v x y, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
        u ∉ B P → v ∉ B P → x ∉ B P → y ∉ B P →
        u ≠ x → v ≠ y → c u x + c v y ≤ c u v + c x y) →
      ∃ l, IsTour r l ∧ (∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) ∧
        ∀ z d, d ≤ H → ((entries (side a H z true d) r l).image (arcName a H D),
          (entries (side a H z false d) r l).image (arcName a H D)) ∈
            namePairs a H D L (2*k) 2 z := by
  let n := Fintype.card V
  obtain ⟨v,_⟩ := T.leaves_nonempty
  obtain ⟨L,hn,hl⟩ : ∃ L : ℕ, n ≤ 2^L ∧ 2^L ≤ 2*n := by
    have hn0 : n ≠ 0 := (Fintype.card_pos_iff.mpr ⟨v⟩).ne'
    refine ⟨Nat.log 2 n + 1, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le, ?_⟩
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn0)
  refine ⟨L,hn,hl,?_⟩
  intro H
  obtain ⟨a,D,hi,ha,hD,hopt⟩ :=
    balanced_optimum (T.toBinarySplitSystem hT hu) B hk L hn ⟨v⟩
  refine ⟨a,D,hi,ha,hD,fun z => ?_,?_⟩
  · unfold namePairs
    apply card_image_le.trans
    exact key_count a H D (L := L) (K := 2*k) 2 z hn hl le_rfl hD
  intro c r hs hg
  obtain ⟨l,ht,ho,hc⟩ := hopt c r hs hg
  exact ⟨l,ht,ho,fun z d hd => entry_names a H D ha hD L z r l ht hd (hc z)⟩

#print axioms bounded_endpoints
#print axioms entry_names
#print axioms namePairs_width
#print axioms balanced_optimum
#print axioms coded_optimum
#print axioms address_hierarchy

end TourDecomposition
