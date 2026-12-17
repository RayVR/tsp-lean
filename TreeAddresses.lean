import TreeBalance
import HierarchyKeys
import Mathlib.Tactic.Choose
import Mathlib.Data.Nat.Log

namespace TourDecomposition
open TreeBalance Finset SelectedCutTours TSPRealTours

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Give each leaf a binary address. Each nonempty prefix class has
the two boundary cuts of its cluster. -/
theorem address_hierarchy {F : Finset (Finset V)} {P : Finset V} {h : ℕ}
    (ht : BalHierarchy F h P) :
    ∃ a : V → ℕ, Set.InjOn a P ∧ (∀ x ∈ P, a x < 2^h) ∧ ∀ d ≤ h, ∀ z ∈ P,
      IsTwoBoundary F (P.filter fun x => block a h d x = block a h d z) := by
  induction ht with
  | @leaf h P hsize hP =>
    refine ⟨fun _ => 0,fun u hu v hv _ => card_le_one.mp hsize.le _ hu _ hv,
      fun _ _ => by positivity,fun d _ z _ => ?_⟩
    simpa [block] using hP
  | @split h P Q R hP _ _ hdisj hunion _ _ ihQ ihR =>
    obtain ⟨a,ha,ha',hQ⟩ := ihQ
    obtain ⟨b,hb,hb',hR⟩ := ihR
    let f := fun x => if x ∈ Q then a x else b x + 2^h
    have fl {x : V} (hx : x ∈ Q) : f x = a x := if_pos hx
    have fr {x : V} (hx : x ∈ R) : f x = b x + 2^h :=
      if_neg (disjoint_left.mp hdisj.symm hx)
    have hf (x : V) (hx : x ∈ P) : f x < 2^(h+1) := by
      rw [← hunion,mem_union] at hx
      rw [pow_succ]
      rcases hx with hx|hx
      · rw [fl hx]; have := ha' x hx; omega
      · rw [fr hx]; have := hb' x hx; omega
    refine ⟨f,?_,hf,?_⟩
    · intro u hu v hv he
      change u ∈ P at hu
      change v ∈ P at hv
      rw [← hunion,mem_union] at hu hv
      rcases hu with hu|hu <;> rcases hv with hv|hv
      · rw [fl hu,fl hv] at he
        exact ha hu hv he
      · rw [fl hu,fr hv] at he
        have := ha' u hu
        omega
      · rw [fr hu,fl hv] at he
        have := ha' v hv
        omega
      · rw [fr hu,fr hv] at he
        exact hb hu hv (Nat.add_right_cancel he)
    intro d hd z hz
    cases d with
    | zero =>
      rw [filter_true_of_mem (fun x hx => by
        simp only [block,Nat.sub_zero,Nat.div_eq_of_lt (hf x hx),Nat.div_eq_of_lt (hf z hz)])]
      exact hP
    | succ d =>
      have hd' : d ≤ h := Nat.le_of_succ_le_succ hd
      have diff : h+1-(d+1) = h-d := by omega
      have left {x : V} (hx : x ∈ Q) : block f (h+1) (d+1) x = block a h d x := by
        simp only [block,fl hx,diff]
      have right {x : V} (hx : x ∈ R) : block f (h+1) (d+1) x = block b h d x + 2^d := by
        simp only [block,fr hx,diff]
        rw [show 2^h = 2^d * 2^(h-d) by rw [← pow_add,Nat.add_sub_of_le hd'],
          Nat.add_mul_div_right _ _ (by positivity : 0 < 2^(h-d))]
      have small {x : V} (hx : x ∈ Q) : block a h d x < 2^d := by
        apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(h-d))).mpr
        rw [← pow_add,Nat.add_sub_of_le hd']
        exact ha' x hx
      rw [← hunion,mem_union] at hz
      rcases hz with hz|hz
      · convert hQ d hd' z hz using 1
        ext x
        simp only [mem_filter]
        by_cases hx : x ∈ Q
        · simp [left hx,left hz,← hunion,hx]
        · rw [← hunion,mem_union]
          by_cases hr : x ∈ R
          · rw [right hr,left hz]
            have := small hz
            simp [hx,show block b h d x + 2^d ≠ block a h d z by omega]
          · simp [hx,hr]
      · convert hR d hd' z hz using 1
        ext x
        simp only [mem_filter]
        by_cases hx : x ∈ R
        · simp [right hx,right hz,← hunion,hx]
        · rw [← hunion,mem_union]
          by_cases hq : x ∈ Q
          · rw [left hq,right hz]
            have := small hq
            simp [hx,show block a h d x ≠ block b h d z + 2^d by omega]
          · simp [hx,hq]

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

/-- A clean entry of a new cluster leaves one of the two initial sides.
The union of the two dirty sets has at most `2*k` vertices. -/
private theorem lift_bounds (F : Finset (Finset V)) (B : Finset V → Finset V)
    {k : ℕ} (hk : ∀ P ∈ F, (B P).card ≤ k)
    (a : V → ℕ) (H : ℕ)
    (hp : ∀ d ≤ H, ∀ z : V,
      IsTwoBoundary F (univ.filter fun x => block a H d x = block a H d z)) :
    ∃ D : ℕ → ℕ → Finset V, (∀ d j, (D d j).card ≤ 2*k) ∧
      ∀ (r : V) (l : List V), (∀ P ∈ F, ∀ t : Bool,
        ((entries (fun v => if v ∈ P then t else !t) r l).filter
          (fun e => e.1 ∉ B P ∧ e.2 ∉ B P)).card ≤ 1) →
      ∀ z t d, d ≤ H → (clean a H D z t r l d).card ≤ 2 := by
  have h (d j : ℕ) : ∃ E : Finset V, E.card ≤ 2*k ∧
      ∀ z t, d ≤ H → block a H d z = j →
      ∀ (r : V) (l : List V), (∀ P ∈ F, ∀ t : Bool,
        ((entries (fun v => if v ∈ P then t else !t) r l).filter
          (fun e => e.1 ∉ B P ∧ e.2 ∉ B P)).card ≤ 1) →
      ((entries (side a H z t d) r l).filter (fun e => e.1 ∉ E ∧ e.2 ∉ E)).card ≤ 2 := by
    by_cases hvalid : d ≤ H ∧ ∃ z, block a H d z = j
    · obtain ⟨hd,z,rfl⟩ := hvalid
      obtain ⟨P,Q,hP,hQ,_,he⟩ := hp d hd z
      have hu : (B P ∪ B Q).card ≤ 2*k :=
        (card_union_le _ _).trans (by have := hk P hP; have := hk Q hQ; omega)
      refine ⟨B P ∪ B Q,hu,?_⟩
      intro w t _ hw r l hc
      have hmem (v : V) : block a H d v = block a H d w ↔ v ∉ P ∧ v ∉ Q := by
        have hv := congrArg (fun X : Finset V => v ∈ X) he
        simpa [hw] using (Iff.of_eq hv)
      let G := fun R : Finset V =>
        (entries (fun v => if v ∈ R then !t else !(!t)) r l).filter
          (fun e => e.1 ∉ B R ∧ e.2 ∉ B R)
      have hcard : (G P ∪ G Q).card ≤ 2 :=
        (card_union_le _ _).trans (Nat.add_le_add (hc P hP (!t)) (hc Q hQ (!t)))
      refine le_trans (card_le_card ?_) hcard
      intro e he'
      cases t <;> simp [G,side,hmem] at he' ⊢ <;> tauto
    · exact ⟨∅,by simp,fun z _ hd hz => (hvalid ⟨hd,z,hz⟩).elim⟩
  choose D hD hclean using h
  exact ⟨D,hD,fun r l hc z t d hd => hclean d _ z t hd rfl r l hc⟩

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
  obtain ⟨D,hD,hclean⟩ := lift_bounds S.sides B hk
    a (3*L) (fun d hd z => hp d hd z (mem_univ z))
  refine ⟨a,D,fun u v h => hinj (mem_univ u) (mem_univ v) h,fun x => ha x (mem_univ x),
    hD,?_⟩
  intro c r hs hg
  let s := fun (P : Finset V) (v : V) => decide (v ∈ P)
  obtain ⟨l,ht,ho,hc⟩ := simultaneous_weak_cuts c hs s S.sides B r
    (compatible_sets S.toSplitSystem) (by
      intro P hP u v x y hu hx hv hy
      simp [s] at hu hx hv hy
      exact hg P hP u v x y hu hx hv hy)
  refine ⟨l,ht,ho,hclean r l (by
    intro P hP t
    cases t
    · have he : (fun v => if v ∈ P then false else !false) = (s P)ᶜ := by
        funext v; by_cases hv : v ∈ P <;> simp [s,hv]
      rw [he]
      exact (hc P hP).2.1
    · have he : (fun v => if v ∈ P then true else !true) = s P := by
        funext v; by_cases hv : v ∈ P <;> simp [s,hv]
      rw [he]
      exact (hc P hP).1)⟩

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
  refine ⟨l,ht,ho,?_⟩
  intro z d hd
  obtain ⟨w,⟨f⟩,⟨g⟩,he⟩ := covers_pairings a H D ha hD L z r l ht hd (hc z)
  let F := arcName a H D
  let q : Σ w : ℕ, (Fin w → V) × (Fin w → V) :=
    ⟨w, fun i => F (f i).val, fun i => F (g i).val⟩
  unfold namePairs
  refine mem_image.mpr ⟨q,(he f g).2.2,?_⟩
  exact Prod.ext (image_enum _ F f) (image_enum _ F g)

#print axioms bounded_endpoints
#print axioms namePairs_width
#print axioms balanced_optimum
#print axioms address_hierarchy

end TourDecomposition
