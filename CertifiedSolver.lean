import CleanSolver

namespace TourDecomposition
open Finset TreeBalance TSPRealTours SelectedCutTours

variable {V : Type*} [LinearOrder V] [Fintype V]
local notation "PortPair" => Finset V × Finset V

/-- Each name has charge at most `L`. Eight names in each direction cost at most
the budget for height `3 * L` and two exterior sides. -/
def acceptPair (a : V → ℕ) (D : ℕ → ℕ → Finset V) (L k : ℕ) (z : V) (p : PortPair) : Bool :=
  if p.1.card ≤ 8 then decide (p.1.card = p.2.card ∧ p.1.card ≤ 2*k+2)
  else passesPorts a (3*L) D L (2*k) 2 z p

theorem acceptPair_eq_true (a : V → ℕ) (D : ℕ → ℕ → Finset V)
    (L k : ℕ) (z : V) (p : PortPair) :
    acceptPair a D L k z p = true ↔ p ∈ portFilter a (3*L) D L (2*k) 2 z := by
  rw [acceptPair]
  split
  · rename_i h
    rw [decide_eq_true_eq,mem_portFilter]
    have hsum (s : Finset V) (hs : s.card ≤ 8) :
        ∑ x ∈ s, charge a (3*L) D L z x ≤ (3*L+L)*2 := by
      refine (sum_le_card_nsmul _ _ L (fun x _ => charge_direct _ _ _ _ _ x)).trans ?_
      rw [smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hs).trans (by omega)
    exact ⟨fun ⟨he,hc⟩ => ⟨he,hc,hsum _ h,hsum _ (he ▸ h)⟩,
      fun ⟨he,hc,_⟩ => ⟨he,hc⟩⟩
  · exact passesPorts_eq_true_iff

/-- Select one city to identify a prefix class. -/
def representative (r : V) (C : Finset V) := if h : C.Nonempty then C.min' h else r

omit [Fintype V] in
theorem representative_mem (r : V) {C : Finset V} (h : C.Nonempty) : representative r C ∈ C := by
  rw [representative,dif_pos h]
  exact min'_mem C h

/-- The vertex tests depend on the tree and its exception sets. -/
def tests (F : Finset (Finset V)) (B : Finset V → Finset V) (t : BinTree V) (r : V)
    (L k : ℕ) (C : Finset V) (p : PortPair) : Bool :=
  let H := 3*L
  acceptPair (t.code H) (cellList F B (t.code H) H) L k (representative r C) p

/-- Rebalance the initial tree. Examine the endpoints only on candidates
that occur in the dynamic program. -/
def optimize (T : BinTree V) (hT : T.DisjointSubtrees) (hu : T.leaves = univ)
    (B : Finset V → Finset V) (k : ℕ) (q : V → V → ℚ) (r : V) : List V :=
  let L := Nat.clog 2 (Fintype.card V)
  let t := T.buildRoot hT hu L (Nat.le_pow_clog (by decide) _)
  solve q r (tests T.sides B t r L k) t

/-- A verified binary tree and weak margins suffice for exact optimization. -/
theorem optimize_exact (T : BinTree V) (hT : T.DisjointSubtrees) (hu : T.leaves = univ)
    (B : Finset V → Finset V) {k : ℕ} (hk : ∀ P ∈ T.sides, (B P).card ≤ k)
    (q : V → V → ℚ) (r : V) (hs : ∀ u v, q u v = q v u)
    (hg : ∀ P ∈ T.sides, ∀ u v x y, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
      u ∉ B P → v ∉ B P → x ∉ B P → y ∉ B P →
      u ≠ x → v ≠ y → q u x + q v y ≤ q u v + q x y) :
    let c := fun u v => (q u v : ℝ)
    let s := optimize T hT hu B k q r
    IsTour r s ∧ ∀ l, IsTour r l → pathCost c r s r ≤ pathCost c r l r := by
  intro c
  let L := Nat.clog 2 (Fintype.card V)
  let H := 3*L
  have hn : Fintype.card V ≤ 2^L := Nat.le_pow_clog (by decide) _
  let t := T.buildRoot hT hu L hn
  let a := t.code H
  let D := cellList T.sides B a H
  have ht : BinTree.BuildSpec T.sides univ H t := BinTree.buildRoot_spec T hT hu L hn
  obtain ⟨hd,ht,hp,hh⟩ := ht
  have hf := fits_of_height hh
  have ha : ∀ x : V, a x < 2^H := fun x => BinTree.code_lt hf (by rw [ht]; simp)
  have hD : ∀ d j, (D d j).card ≤ 2*k := fun _ _ => boundaryList_size _ _ hk _
  have had (d : ℕ) (he : d ≤ H) (z : V) :
      IsTwoBoundary T.sides (univ.filter fun x => block a H d x = block a H d z) := by
    rw [← ht]
    exact hp _ (BinTree.prefixCell_mem_subtrees hd hf he (by rw [ht]; simp))
  obtain ⟨l,hl,ho,hclean⟩ :=
    coded_optimum (T.toBinarySplitSystem hT hu) B a H had c r
      (by intro u v; simp only [c,hs u v]) (by
        intro P hP u v x y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
        dsimp only [c]
        exact_mod_cast hg P hP u v x y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀)
  let A := fun C => portFilter a H D L (2*k) 2 (representative r C)
  refine solve_exact q r (tests T.sides B t r L k) A
    (fun C p => acceptPair_eq_true a D L k (representative r C) p)
    t hd ht _ (name_endpoint a H D) hl ho ?_
  intro C hC
  let z := representative r C
  have hz : z ∈ C := representative_mem r (BinTree.nonempty_of_mem_subtrees hC)
  obtain ⟨d,he,hcell⟩ := BinTree.subtree_eq_prefixCell hd hf hC
  have hc : C = univ.filter fun x => block a H d x = block a H d z := by
    simpa only [BinTree.prefixCell,ht] using hcell z hz
  have heq := ports_at_prefix a H D z d hl
  dsimp only at heq
  rw [← hc] at heq
  rw [heq]
  apply (acceptPair_eq_true a D L k z _).mpr
  exact prefix_pair_mem_portFilter a H D L (2*k) 2 z r l hl d
    (entry_names a H D ha hD L z r l hl he (hclean z))

/-- The test detects duplicate leaf labels in sibling subtrees. -/
def distinctLeaves : BinTree V → Bool
  | .leaf _ => true
  | .node l t => decide (Disjoint l.leaves t.leaves) && (distinctLeaves l && distinctLeaves t)

omit [Fintype V] in
theorem distinctLeaves_iff (t : BinTree V) : distinctLeaves t = true ↔ t.DisjointSubtrees := by
  induction t with
  | leaf v => simp [distinctLeaves,BinTree.DisjointSubtrees]
  | node l t il it => simp [distinctLeaves,BinTree.DisjointSubtrees,il,it]

private def exchangeTest (q : V → V → ℚ) (P D : Finset V) (u v x y : V) : Bool :=
  decide ((((u ∉ P ∧ x ∉ P) ∧ (v ∈ P ∧ y ∈ P)) ∧
    ((u ∉ D ∧ v ∉ D) ∧ (x ∉ D ∧ y ∉ D)) ∧
    (u ≠ x ∧ v ≠ y)) → q u x + q v y ≤ q u v + q x y)

/-- Examine the input costs and exception lists on the supplied sides.
The filter visits only the sides of the tree. -/
def accepts (T : BinTree V) (B : Finset V → Finset V) (k : ℕ) (q : V → V → ℚ) : Bool :=
  distinctLeaves T && decide (T.leaves = univ) && decide (∀ u v, q u v = q v u) &&
    decide (T.sides.filter (fun P => (B P).card ≤ k ∧
      ∀ u v x y, exchangeTest q P (B P) u v x y = true) = T.sides)

theorem accepts_iff (T : BinTree V) (B : Finset V → Finset V) (k : ℕ) (q : V → V → ℚ) :
    accepts T B k q = true ↔
    T.DisjointSubtrees ∧ T.leaves = univ ∧ (∀ u v, q u v = q v u) ∧
    (∀ P ∈ T.sides, (B P).card ≤ k) ∧
    (∀ P ∈ T.sides, ∀ u v x y, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
      u ∉ B P → v ∉ B P → x ∉ B P → y ∉ B P →
      u ≠ x → v ≠ y → q u x + q v y ≤ q u v + q x y) := by
  simp only [accepts,Bool.and_eq_true,distinctLeaves_iff,decide_eq_true_eq,filter_eq_self,
    exchangeTest,and_assoc,and_imp]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => ⟨fun P hP => (h P hP).1,fun P hP => (h P hP).2⟩,
     fun ⟨hk,hg⟩ P hP => ⟨hk P hP,hg P hP⟩⟩

/-- Invalid certificates give no tour. A zero exception limit uses the initial tree. -/
def solveChecked (T : BinTree V) (B : Finset V → Finset V) (k : ℕ) (q : V → V → ℚ) (r : V) :
    Option (List V) :=
  if h : accepts T B k q then
    let h' := (accepts_iff T B k q).mp h
    some (if k = 0 then solve q r Clean.pass T else optimize T h'.1 h'.2.1 B k q r)
  else none

theorem solveChecked_isSome (T : BinTree V) (B : Finset V → Finset V)
    (k : ℕ) (q : V → V → ℚ) (r : V) :
    (solveChecked T B k q r).isSome = accepts T B k q := by
  unfold solveChecked
  split <;> simp_all

/-- Each output tour has minimum cost for the input table. -/
theorem solveChecked_sound {T : BinTree V} {B : Finset V → Finset V}
    {k : ℕ} {q : V → V → ℚ} {r : V} {s : List V} (h : solveChecked T B k q r = some s) :
    let c := fun u v => (q u v : ℝ)
    IsTour r s ∧ ∀ l, IsTour r l → pathCost c r s r ≤ pathCost c r l r := by
  unfold solveChecked at h
  split at h
  · rename_i hac
    obtain ⟨hd,hu,hs,hk,hg⟩ := (accepts_iff _ _ _ _).mp hac
    obtain rfl := Option.some.inj h
    split
    · rename_i he
      subst k
      refine Clean.solve_clean_exact T hd hu q r hs ?_
      intro P hP u v x y hu hx hv hy
      have hb : B P = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk P hP))
      exact hg P hP u v x y hu hx hv hy (by simp [hb]) (by simp [hb])
        (by simp [hb]) (by simp [hb])
    · exact optimize_exact T hd hu B hk q r hs hg
  · contradiction

#print axioms solveChecked
#print axioms solveChecked_isSome
#print axioms solveChecked_sound
#print axioms optimize
#print axioms optimize_exact
end TourDecomposition
