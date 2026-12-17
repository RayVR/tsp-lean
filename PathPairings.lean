import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank

open scoped BigOperators

namespace PathPairings

section OrbitAndGraph

variable {I : Type*}

/-- A permutation has one orbit when all elements are in the same cycle. -/
def HasOneOrbit (σ : Equiv.Perm I) : Prop :=
  ∀ i j : I, σ.SameCycle i j

/-- The two pairings give one cycle when `g.symm * f` has one orbit. -/
def Compatible (f g : Equiv.Perm I) : Prop :=
  HasOneOrbit (g.symm * f)

/-- A permutation has one orbit if and only if each element is in the cycle of the anchor. -/
theorem hasOneOrbit_iff_anchor (r : I) (σ : Equiv.Perm I) :
    HasOneOrbit σ ↔ ∀ i : I, σ.SameCycle r i := by
  constructor
  · intro h i
    exact h r i
  · intro h i j
    exact (h i).symm.trans (h j)

/-- Compatibility is symmetric in the interior and exterior pairings. -/
theorem compatible_comm (f g : Equiv.Perm I) :
    Compatible f g ↔ Compatible g f := by
  have hinv : (f.symm * g : Equiv.Perm I) = (g.symm * f : Equiv.Perm I)⁻¹ := by
    change f⁻¹ * g = (g⁻¹ * f)⁻¹
    simp [mul_inv_rev]
  constructor <;> intro h i j
  · rw [hinv]
    exact (h i j).inv
  · have h' := h i j
    rw [hinv] at h'
    simpa using h'.inv

/-- Bipartite union graph of two pairings on incoming and outgoing ports. -/
def unionGraph (f g : Equiv.Perm I) : SimpleGraph (I ⊕ I) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr o => f i = o ∨ g i = o
    | Sum.inr o, Sum.inl i => f i = o ∨ g i = o
    | _, _ => False
  symm := by
    intro u v h
    cases u <;> cases v <;> exact h
  loopless := by
    intro u h
    cases u <;> exact h

private lemma unionGraph_step (f g : Equiv.Perm I) (i : I) :
    (unionGraph f g).Reachable (Sum.inl i) (Sum.inl ((g.symm * f) i)) := by
  have h1 : (unionGraph f g).Adj (Sum.inl i) (Sum.inr (f i)) := Or.inl rfl
  have h2 : (unionGraph f g).Adj (Sum.inr (f i)) (Sum.inl ((g.symm * f) i)) := by
    right
    simp [Equiv.Perm.mul_apply]
  exact h1.reachable.trans h2.reachable

private lemma unionGraph_step_inv (f g : Equiv.Perm I) (i : I) :
    (unionGraph f g).Reachable (Sum.inl i) (Sum.inl ((g.symm * f : Equiv.Perm I)⁻¹ i)) := by
  let σ : Equiv.Perm I := g.symm * f
  have h := unionGraph_step f g (σ⁻¹ i)
  have heq : σ (σ⁻¹ i) = i := by simp
  change (unionGraph f g).Reachable (Sum.inl (σ⁻¹ i)) (Sum.inl (σ (σ⁻¹ i))) at h
  rw [heq] at h
  exact h.symm

private lemma unionGraph_zpow_reachable (f g : Equiv.Perm I) (k : ℤ) :
    ∀ i : I, (unionGraph f g).Reachable (Sum.inl i) (Sum.inl (((g.symm * f : Equiv.Perm I) ^ k) i)) := by
  let σ : Equiv.Perm I := g.symm * f
  refine Int.induction_on k ?_ ?_ ?_
  · intro i
    simpa using (SimpleGraph.Reachable.refl (G := unionGraph f g) (Sum.inl i))
  · intro n ih i
    rw [zpow_add_one, Equiv.Perm.mul_apply]
    exact (unionGraph_step f g i).trans (ih (σ i))
  · intro n ih i
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    exact (unionGraph_step_inv f g i).trans (ih (σ⁻¹ i))

/-- A binary coloring of the incoming and outgoing ports. -/
abbrev Coloring (I : Type*) := (I → Bool) × (I → Bool)

/-- A coloring respects a pairing if each matched edge has equal colors at its endpoints. -/
def MatchesColoring (f : Equiv.Perm I) (c : Coloring I) : Prop :=
  ∀ i : I, c.1 i = c.2 (f i)

private lemma coloring_const_on_walk {f g : Equiv.Perm I} {c : Coloring I}
    (hf : MatchesColoring f c) (hg : MatchesColoring g c) :
    ∀ {u v : I ⊕ I}, (unionGraph f g).Walk u v →
      Sum.elim c.1 c.2 u = Sum.elim c.1 c.2 v := by
  intro u v w
  induction w with
  | nil => rfl
  | @cons x y z hadj _ ih =>
    have hxy : Sum.elim c.1 c.2 x = Sum.elim c.1 c.2 y := by
      cases x with
      | inl i =>
        cases y with
        | inl j => exact False.elim hadj
        | inr o =>
          rcases hadj with rfl | rfl
          · exact hf i
          · exact hg i
      | inr o =>
        cases y with
        | inl i =>
          rcases hadj with rfl | rfl
          · exact (hf i).symm
          · exact (hg i).symm
        | inr p => exact False.elim hadj
    exact hxy.trans ih

private lemma invariant_zpow {α : Type*} (σ : Equiv.Perm I) (c : I → α)
    (h : ∀ i : I, c (σ i) = c i) (k : ℤ) :
    ∀ i : I, c ((σ ^ k) i) = c i := by
  have hinv : ∀ i : I, c (σ⁻¹ i) = c i := by
    intro i
    have h1 := h (σ⁻¹ i)
    have h2 : σ (σ⁻¹ i) = i := by simp
    rw [h2] at h1
    exact h1.symm
  refine Int.induction_on k ?_ ?_ ?_
  · intro i
    simp
  · intro n ih i
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h]
  · intro n ih i
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv]

/-- All colorings that respect the two pairings are constant if and only if `g.symm * f` has one orbit. -/
theorem common_coloring_const_iff_hasOneOrbit [Nonempty I] (f g : Equiv.Perm I) :
    (∀ c : Coloring I, MatchesColoring f c → MatchesColoring g c →
      ∃ b : Bool, c = (fun _ => b, fun _ => b)) ↔
    HasOneOrbit (g.symm * f) := by
  classical
  let σ : Equiv.Perm I := g.symm * f
  change _ ↔ HasOneOrbit σ
  constructor
  · intro hconst
    obtain ⟨r⟩ := ‹Nonempty I›
    rw [hasOneOrbit_iff_anchor r]
    intro i
    by_contra hni
    let c : Coloring I :=
      (fun x => decide (¬ σ.SameCycle r x),
       fun o => decide (¬ σ.SameCycle r (g.symm o)))
    have hstep : ∀ x : I, σ.SameCycle r (σ x) ↔ σ.SameCycle r x := by
      intro x
      have hsc : σ.SameCycle x (σ x) := ⟨1, by simp⟩
      exact ⟨fun h => h.trans hsc.symm, fun h => h.trans hsc⟩
    have hf : MatchesColoring f c := by
      intro x
      change decide (¬ σ.SameCycle r x) = decide (¬ σ.SameCycle r (σ x))
      simp [hstep x]
    have hg : MatchesColoring g c := by
      intro x
      simp [c]
    obtain ⟨b, hb⟩ := hconst c hf hg
    have hr : c.1 r = b := congrArg (fun p => p.1 r) hb
    have hi : c.1 i = b := congrArg (fun p => p.1 i) hb
    have hr0 : c.1 r = false := by
      simp [c, Equiv.Perm.SameCycle.refl]
    have hi1 : c.1 i = true := by
      simp [c, hni]
    rw [hr0] at hr
    rw [hi1, ← hr] at hi
    exact Bool.noConfusion hi
  · intro horb c hf hg
    obtain ⟨r⟩ := ‹Nonempty I›
    have hinv : ∀ x : I, c.1 (σ x) = c.1 x := by
      intro x
      have h1 := hg (σ x)
      have h2 : g (σ x) = f x := by
        simp [σ, Equiv.Perm.mul_apply]
      rw [h2] at h1
      exact h1.trans (hf x).symm
    have hc1 : ∀ x : I, c.1 x = c.1 r := by
      intro x
      obtain ⟨k, hk⟩ := horb r x
      rw [← hk]
      exact invariant_zpow σ c.1 hinv k r
    refine ⟨c.1 r, Prod.ext ?_ ?_⟩
    · funext x
      exact hc1 x
    · funext o
      have h1 := (hg (g.symm o)).symm
      simp only [Equiv.apply_symm_apply] at h1
      exact h1.trans (hc1 (g.symm o))

/-- The bipartite union graph is connected if and only if `g.symm * f` has one orbit. -/
theorem connected_unionGraph_iff_hasOneOrbit [Nonempty I] (f g : Equiv.Perm I) :
    (unionGraph f g).Connected ↔ HasOneOrbit (g.symm * f) := by
  constructor
  · intro hconn
    rw [← common_coloring_const_iff_hasOneOrbit]
    intro c hf hg
    obtain ⟨r⟩ := ‹Nonempty I›
    refine ⟨c.1 r, Prod.ext ?_ ?_⟩
    · funext i
      obtain ⟨w⟩ := hconn (Sum.inl i) (Sum.inl r)
      exact coloring_const_on_walk hf hg w
    · funext o
      obtain ⟨w⟩ := hconn (Sum.inr o) (Sum.inl r)
      exact coloring_const_on_walk hf hg w
  · intro horb
    haveI : Nonempty (I ⊕ I) := ⟨Sum.inl (Classical.arbitrary I)⟩
    refine SimpleGraph.Connected.mk ?_
    intro u v
    have hinl : ∀ i j : I, (unionGraph f g).Reachable (Sum.inl i) (Sum.inl j) := by
      intro i j
      obtain ⟨k, hk⟩ := horb i j
      rw [← hk]
      exact unionGraph_zpow_reachable f g k i
    have hinr : ∀ o : I, (unionGraph f g).Reachable (Sum.inl (f.symm o)) (Sum.inr o) := by
      intro o
      have hadj : (unionGraph f g).Adj (Sum.inl (f.symm o)) (Sum.inr o) := by
        left
        simp
      exact hadj.reachable
    cases u with
    | inl i =>
      cases v with
      | inl j => exact hinl i j
      | inr o => exact (hinl i (f.symm o)).trans (hinr o)
    | inr o =>
      cases v with
      | inl j => exact (hinr o).symm.trans (hinl (f.symm o) j)
      | inr p => exact (hinr o).symm.trans ((hinl (f.symm o) (f.symm p)).trans (hinr p))

/-- The `ZMod 2` subspace of anchored functions invariant with respect to `σ`. -/
def invariantSubspace (r : I) (σ : Equiv.Perm I) : Submodule (ZMod 2) (I → ZMod 2) where
  carrier := { c : I → ZMod 2 | c r = 0 ∧ ∀ i : I, c (σ i) = c i }
  zero_mem' := ⟨rfl, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨har, ha⟩ ⟨hbr, hb⟩
    refine ⟨?_, ?_⟩
    · simp [har, hbr]
    · intro i
      simp [ha i, hb i]
  smul_mem' := by
    rintro k a ⟨har, ha⟩
    refine ⟨?_, ?_⟩
    · simp [har]
    · intro i
      simp [ha i]

private lemma invariantSubspace_eq_bot_iff (r : I) (σ : Equiv.Perm I) :
    invariantSubspace r σ = ⊥ ↔ HasOneOrbit σ := by
  classical
  constructor
  · intro hbot
    rw [hasOneOrbit_iff_anchor r]
    intro i
    by_contra hni
    let c : I → ZMod 2 := fun x => if σ.SameCycle r x then 0 else 1
    have hstep : ∀ x : I, σ.SameCycle r (σ x) ↔ σ.SameCycle r x := by
      intro x
      have hsc : σ.SameCycle x (σ x) := ⟨1, by simp⟩
      exact ⟨fun h => h.trans hsc.symm, fun h => h.trans hsc⟩
    have hc : c ∈ invariantSubspace r σ := by
      refine ⟨?_, ?_⟩
      · simp [c, Equiv.Perm.SameCycle.refl]
      · intro x
        simp [c, hstep x]
    rw [hbot, Submodule.mem_bot] at hc
    have hi : c i = 0 := congrFun hc i
    have hi1 : c i = 1 := by simp [c, hni]
    rw [hi1] at hi
    exact one_ne_zero hi
  · intro horb
    rw [Submodule.eq_bot_iff]
    intro c hc
    funext i
    obtain ⟨k, hk⟩ := horb r i
    rw [← hk, invariant_zpow σ c hc.2 k r, hc.1]
    rfl

end OrbitAndGraph

section DotProductCharacterization

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Binary colorings that set the anchored incoming port to `false`. -/
abbrev RootedColoring (I : Type*) (r : I) :=
  { c : Coloring I // c.1 r = false }

/-- Indicator vector of a pairing with entries in `ZMod 2`. -/
def indicator (r : I) (f : Equiv.Perm I) : RootedColoring I r → ZMod 2 :=
  fun c => if ∀ i : I, c.1.1 i = c.1.2 (f i) then 1 else 0

/-- Number of rooted binary colorings. -/
theorem card_rootedColoring (r : I) :
    Fintype.card (RootedColoring I r) = 2 ^ (2 * Fintype.card I - 1) := by
  let e : RootedColoring I r ≃ ({ i : I // i ≠ r } → Bool) × (I → Bool) :=
    { toFun := fun c => (fun i => c.1.1 i.1, c.1.2)
      invFun := fun p =>
        ⟨(fun i => if h : i = r then false else p.1 ⟨i, h⟩, p.2), by simp⟩
      left_inv := by
        intro c
        ext i
        · by_cases h : i = r
          · subst h
            simpa using c.2.symm
          · simp [h]
        · rfl
      right_inv := by
        intro p
        ext i
        · simp [i.2]
        · rfl }
  have hne : Fintype.card { i : I // i ≠ r } = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun i : I => i = r)]
    have h1 : Fintype.card { x : I // x = r } = 1 := Fintype.card_unique
    rw [h1]
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, hne, ← pow_add]
  have hpos : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨r⟩
  congr 1
  omega

/-- There are at most `2 ^ (2 * w)` rooted binary colorings. -/
theorem card_rootedColoring_le (r : I) :
    Fintype.card (RootedColoring I r) ≤ 2 ^ (2 * Fintype.card I) := by
  rw [card_rootedColoring]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

private def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

private lemma zmod2ToBool_boolToZMod2 (b : Bool) :
    zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

private lemma boolToZMod2_zmod2ToBool (x : ZMod 2) :
    boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> decide

/-- The rooted colorings that respect `f` and `g` correspond to the invariant `ZMod 2` subspace. -/
def commonRootedEquiv (r : I) (f g : Equiv.Perm I) :
    { c : RootedColoring I r // MatchesColoring f c.1 ∧ MatchesColoring g c.1 } ≃
      invariantSubspace r (g.symm * f) where
  toFun c :=
    ⟨fun i => boolToZMod2 (c.1.1.1 i), by
      refine ⟨?_, ?_⟩
      · simp [boolToZMod2, c.1.2]
      · intro i
        have h1 := c.2.2 ((g.symm * f) i)
        have h2 : g ((g.symm * f) i) = f i := by
          simp [Equiv.Perm.mul_apply]
        rw [h2] at h1
        have h3 : c.1.1.1 ((g.symm * f) i) = c.1.1.1 i := h1.trans (c.2.1 i).symm
        dsimp only
        rw [h3]⟩
  invFun v :=
    ⟨⟨(fun i => zmod2ToBool (v.1 i), fun o => zmod2ToBool (v.1 (g.symm o))), by
        have hr : v.1 r = 0 := v.2.1
        simp [zmod2ToBool, hr]⟩,
      ⟨by
        intro i
        have hi : v.1 ((g.symm * f) i) = v.1 i := v.2.2 i
        simpa [Equiv.Perm.mul_apply] using congrArg zmod2ToBool hi.symm,
       by
        intro i
        simp⟩⟩
  left_inv c := by
    ext i
    · exact zmod2ToBool_boolToZMod2 (c.1.1.1 i)
    · have h1 := c.2.2 (g.symm i)
      simp only [Equiv.apply_symm_apply] at h1
      rw [← h1]
      exact zmod2ToBool_boolToZMod2 (c.1.1.1 (g.symm i))
  right_inv v := by
    ext i
    exact boolToZMod2_zmod2ToBool (v.1 i)

private lemma zmod2_card_eq_one_iff_subsingleton
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] :
    (Fintype.card V : ZMod 2) = 1 ↔ Subsingleton V := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2]
  constructor
  · intro h
    cases hd : Module.finrank (ZMod 2) V with
    | zero =>
      exact (Module.finrank_zero_iff (R := ZMod 2) (M := V)).mp hd
    | succ n =>
      rw [hd, zero_pow (Nat.succ_ne_zero n)] at h
      exact False.elim (zero_ne_one h)
  · intro hsub
    have hd : Module.finrank (ZMod 2) V = 0 :=
      (Module.finrank_zero_iff (R := ZMod 2) (M := V)).mpr hsub
    rw [hd, pow_zero]

/-- The `ZMod 2` dot product counts rooted colorings that respect the two pairings. -/
theorem dotProduct_indicator_eq_card (r : I) (f g : Equiv.Perm I) :
    dotProduct (indicator r f) (indicator r g) =
      (Nat.card (invariantSubspace r (g.symm * f)) : ZMod 2) := by
  classical
  have hterm :
      ∀ c : RootedColoring I r,
        indicator r f c * indicator r g c =
          if MatchesColoring f c.1 ∧ MatchesColoring g c.1 then (1 : ZMod 2) else 0 := by
    intro c
    by_cases hf : MatchesColoring f c.1 <;> by_cases hg : MatchesColoring g c.1
    all_goals
      unfold MatchesColoring at hf hg
      unfold indicator MatchesColoring
      simp [hf, hg]
  simp_rw [dotProduct, hterm]
  rw [Finset.sum_boole, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  congr 1
  exact Fintype.card_congr (commonRootedEquiv r f g)

/-- The `ZMod 2` dot product equals one if and only if `g.symm * f` has one orbit. -/
theorem dotProduct_indicator_eq_one_iff (r : I) (f g : Equiv.Perm I) :
    dotProduct (indicator r f) (indicator r g) = 1 ↔ Compatible f g := by
  classical
  rw [dotProduct_indicator_eq_card, Nat.card_eq_fintype_card, zmod2_card_eq_one_iff_subsingleton]
  have hsub :
      Subsingleton (invariantSubspace r (g.symm * f)) ↔
        invariantSubspace r (g.symm * f) = ⊥ := by
    constructor
    · intro h
      rw [Submodule.eq_bot_iff]
      intro x hx
      have heq : (⟨x, hx⟩ : invariantSubspace r (g.symm * f)) = 0 := Subsingleton.elim _ _
      exact congrArg Subtype.val heq
    · intro h
      refine ⟨fun a b => Subtype.ext ?_⟩
      have ha : a.1 = 0 := (Submodule.eq_bot_iff _).mp h a.1 a.2
      have hb : b.1 = 0 := (Submodule.eq_bot_iff _).mp h b.1 b.2
      exact ha.trans hb.symm
  rw [hsub, invariantSubspace_eq_bot_iff]
  rfl

/-- The `ZMod 2` dot product equals one if and only if the union graph is connected. -/
theorem dotProduct_indicator_eq_one_iff_connected (r : I) (f g : Equiv.Perm I) :
    dotProduct (indicator r f) (indicator r g) = 1 ↔ (unionGraph f g).Connected := by
  haveI : Nonempty I := ⟨r⟩
  rw [dotProduct_indicator_eq_one_iff, Compatible, connected_unionGraph_iff_hasOneOrbit]

/-- The `ZMod 2` dot product is nonzero if and only if the two pairings are compatible. -/
theorem dotProduct_indicator_ne_zero_iff (r : I) (f g : Equiv.Perm I) :
    dotProduct (indicator r f) (indicator r g) ≠ 0 ↔ Compatible f g := by
  rw [← dotProduct_indicator_eq_one_iff r f g]
  generalize dotProduct (indicator r f) (indicator r g) = x
  fin_cases x <;> simp

/-- Indicator value of the `ZMod 2` dot product. -/
theorem dotProduct_indicator_eq_ite (r : I) (f g : Equiv.Perm I) [Decidable (Compatible f g)] :
    dotProduct (indicator r f) (indicator r g) = if Compatible f g then 1 else 0 := by
  split_ifs with h
  · exact (dotProduct_indicator_eq_one_iff r f g).mpr h
  · by_contra hne
    exact h ((dotProduct_indicator_ne_zero_iff r f g).mp hne)

end DotProductCharacterization

section RepresentativeFamily

private lemma linearIndependent_insert_finset
    {α : Type*} [DecidableEq α] {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : α → V) {S : Finset α} {m : α}
    (hm : m ∉ S)
    (hli : LinearIndependent K (fun s : S => v s.1))
    (hnot : v m ∉ Submodule.span K (v '' (S : Set α))) :
    LinearIndependent K (fun s : (insert m S : Finset α) => v s.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum :
      c ⟨m, Finset.mem_insert_self m S⟩ • v m +
        ∑ s : S, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • v s.1 = 0 := by
    have h1 :
        ∑ s : (insert m S : Finset α), c s • v s.1 =
          ∑ x ∈ insert m S, if hx : x ∈ insert m S then c ⟨x, hx⟩ • v x else 0 := by
      rw [← Finset.sum_attach (insert m S)]
      refine Finset.sum_congr rfl ?_
      intro s _
      simp [s.2]
    rw [h1, Finset.sum_insert hm, dif_pos (Finset.mem_insert_self m S)] at hc
    have h2 :
        ∑ x ∈ S, (if hx : x ∈ insert m S then c ⟨x, hx⟩ • v x else 0) =
          ∑ s : S, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • v s.1 := by
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl ?_
      intro s _
      simp [Finset.mem_insert_of_mem s.2]
    rw [h2] at hc
    exact hc
  have hcm : c ⟨m, Finset.mem_insert_self m S⟩ = 0 := by
    by_contra hne
    have hspan_sum :
        (∑ s : S, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • v s.1) ∈
          Submodule.span K (v '' (S : Set α)) := by
      refine Submodule.sum_mem _ ?_
      intro s _
      refine Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨s.1, s.2, rfl⟩
    have hvm :
        v m = (-(c ⟨m, Finset.mem_insert_self m S⟩)⁻¹) •
          ∑ s : S, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • v s.1 := by
      have hsub :
          c ⟨m, Finset.mem_insert_self m S⟩ • v m =
            -(∑ s : S, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • v s.1) :=
        eq_neg_of_add_eq_zero_left hsum
      calc
        v m = (c ⟨m, Finset.mem_insert_self m S⟩)⁻¹ •
            (c ⟨m, Finset.mem_insert_self m S⟩ • v m) := by
          rw [inv_smul_smul₀ hne]
        _ = (c ⟨m, Finset.mem_insert_self m S⟩)⁻¹ •
            -(∑ s : S, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • v s.1) := by
          rw [hsub]
        _ = (-(c ⟨m, Finset.mem_insert_self m S⟩)⁻¹) •
            ∑ s : S, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • v s.1 := by
          rw [smul_neg, neg_smul]
    apply hnot
    rw [hvm]
    exact Submodule.smul_mem _ _ hspan_sum
  have hrest : ∑ s : S, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • v s.1 = 0 := by
    simpa [hcm] using hsum
  have hzeroS : ∀ s : S, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ = 0 :=
    (Fintype.linearIndependent_iff.mp hli) _ hrest
  intro s
  rcases Finset.mem_insert.mp s.2 with hsm | hs
  · have hseq : s = ⟨m, Finset.mem_insert_self m S⟩ := Subtype.ext hsm
    rw [hseq]
    exact hcm
  · exact hzeroS ⟨s.1, hs⟩

/-- Each finite weighted family has a linearly independent subfamily.
That subfamily spans each element at equal or lower cost. -/
theorem exists_linearIndependent_cost_span
    {α : Type*} [DecidableEq α] {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : α → V) (cost : α → ℝ) (F : Finset α) :
    ∃ S ⊆ F,
      LinearIndependent K (fun s : S => v s.1) ∧
      ∀ f ∈ F, v f ∈ Submodule.span K (v '' { s : α | s ∈ S ∧ cost s ≤ cost f }) := by
  classical
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    rcases F.eq_empty_or_nonempty with rfl | hF
    · refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩
      · exact linearIndependent_empty_type
      · intro f hf
        exact False.elim (Finset.not_mem_empty f hf)
    · obtain ⟨m, hmF, hmax⟩ := Finset.exists_max_image F cost hF
      let F' : Finset α := F.erase m
      have hcard' : F'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hmF
      obtain ⟨S', hS'sub, hli', hspan'⟩ := ih F'.card hcard' F' rfl
      have hS'F : S' ⊆ F := hS'sub.trans (Finset.erase_subset m F)
      by_cases hmem : v m ∈ Submodule.span K (v '' (S' : Set α))
      · refine ⟨S', hS'F, hli', ?_⟩
        intro f hf
        by_cases hfm : f = m
        · rw [hfm]
          have hsub : v '' (S' : Set α) ⊆ v '' { s : α | s ∈ S' ∧ cost s ≤ cost m } := by
            rintro _ ⟨s, hs, rfl⟩
            exact ⟨s, ⟨hs, hmax s (hS'F hs)⟩, rfl⟩
          exact Submodule.span_mono hsub hmem
        · exact hspan' f (Finset.mem_erase.mpr ⟨hfm, hf⟩)
      · have hmNotS' : m ∉ S' := fun hmS' => (Finset.mem_erase.mp (hS'sub hmS')).1 rfl
        refine ⟨insert m S', Finset.insert_subset hmF hS'F, ?_, ?_⟩
        · exact linearIndependent_insert_finset v hmNotS' hli' hmem
        · intro f hf
          by_cases hfm : f = m
          · rw [hfm]
            exact Submodule.subset_span ⟨m, ⟨Finset.mem_insert_self m S', le_rfl⟩, rfl⟩
          · have hsub :
                v '' { s : α | s ∈ S' ∧ cost s ≤ cost f } ⊆
                  v '' { s : α | s ∈ insert m S' ∧ cost s ≤ cost f } := by
              rintro _ ⟨s, ⟨hs, hcs⟩, rfl⟩
              exact ⟨s, ⟨Finset.mem_insert_of_mem hs, hcs⟩, rfl⟩
            exact Submodule.span_mono hsub (hspan' f (Finset.mem_erase.mpr ⟨hfm, hf⟩))

/-- Representative-family reduction that gives the size bound `2 ^ (2 * w - 1)`. -/
theorem exists_representative_family_sharp
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (F : Finset (Equiv.Perm I)) (cost : Equiv.Perm I → ℝ) :
    ∃ S ⊆ F,
      S.card ≤ 2 ^ (2 * Fintype.card I - 1) ∧
      ∀ g : Equiv.Perm I, ∀ f ∈ F, Compatible f g →
        ∃ f' ∈ S, Compatible f' g ∧ cost f' ≤ cost f := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨r⟩ := ‹Nonempty I›
  obtain ⟨S, hSF, hli, hspan⟩ :=
    exists_linearIndependent_cost_span (K := ZMod 2) (indicator r) cost F
  refine ⟨S, hSF, ?_, ?_⟩
  · have hle : Fintype.card S ≤ Module.finrank (ZMod 2) (RootedColoring I r → ZMod 2) :=
      LinearIndependent.fintype_card_le_finrank hli
    rw [Fintype.card_coe, Module.finrank_pi, card_rootedColoring] at hle
    exact hle
  · intro g f hfF hcomp
    let L : (RootedColoring I r → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => dotProduct x (indicator r g)
        map_add' := fun x y => add_dotProduct x y (indicator r g)
        map_smul' := fun k x => smul_dotProduct k x (indicator r g) }
    by_contra hnone
    push_neg at hnone
    have hker :
        Submodule.span (ZMod 2)
          (indicator r '' { s : Equiv.Perm I | s ∈ S ∧ cost s ≤ cost f }) ≤
          LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨s, ⟨hsS, hcs⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hnc : ¬ Compatible s g := fun hcsg => not_le.mpr (hnone s hsS hcsg) hcs
      by_contra hne
      exact hnc ((dotProduct_indicator_ne_zero_iff r s g).mp hne)
    have hzero : L (indicator r f) = 0 := LinearMap.mem_ker.mp (hker (hspan f hfF))
    exact ((dotProduct_indicator_ne_zero_iff r f g).mpr hcomp) hzero

/-- Representative-family reduction that gives the size bound `2 ^ (2 * w)`. -/
theorem exists_representative_family
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (F : Finset (Equiv.Perm I)) (cost : Equiv.Perm I → ℝ) :
    ∃ S ⊆ F,
      S.card ≤ 2 ^ (2 * Fintype.card I) ∧
      ∀ g : Equiv.Perm I, ∀ f ∈ F, Compatible f g →
        ∃ f' ∈ S, Compatible f' g ∧ cost f' ≤ cost f := by
  obtain ⟨S, hSF, hcard, hrep⟩ := exists_representative_family_sharp F cost
  refine ⟨S, hSF, ?_, hrep⟩
  exact hcard.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

/-- Representative-family reduction that keeps the minimum compatible cost for each exterior pairing. -/
theorem exists_representative_family_minCost
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (F : Finset (Equiv.Perm I)) (cost : Equiv.Perm I → ℝ) :
    ∃ S ⊆ F,
      S.card ≤ 2 ^ (2 * Fintype.card I) ∧
      ∀ (g : Equiv.Perm I) [DecidablePred (fun f => Compatible f g)]
        (hF : (F.filter (fun f => Compatible f g)).Nonempty),
        ∃ hS : (S.filter (fun f => Compatible f g)).Nonempty,
          (S.filter (fun f => Compatible f g)).inf' hS cost =
          (F.filter (fun f => Compatible f g)).inf' hF cost := by
  obtain ⟨S, hSF, hcard, hrep⟩ := exists_representative_family F cost
  refine ⟨S, hSF, hcard, ?_⟩
  intro g _ hF
  obtain ⟨f0, hf0, hf0min⟩ := Finset.exists_min_image (F.filter (fun f => Compatible f g)) cost hF
  obtain ⟨hf0F, hf0c⟩ := Finset.mem_filter.mp hf0
  obtain ⟨f1, hf1S, hf1c, hf1le⟩ := hrep g f0 hf0F hf0c
  have hf1mem : f1 ∈ S.filter (fun f => Compatible f g) := Finset.mem_filter.mpr ⟨hf1S, hf1c⟩
  refine ⟨⟨f1, hf1mem⟩, le_antisymm ?_ ?_⟩
  · calc
      (S.filter (fun f => Compatible f g)).inf' ⟨f1, hf1mem⟩ cost ≤ cost f1 :=
        Finset.inf'_le cost hf1mem
      _ ≤ cost f0 := hf1le
      _ ≤ (F.filter (fun f => Compatible f g)).inf' hF cost :=
        Finset.le_inf' hF cost (fun f hf => hf0min f hf)
  · refine Finset.le_inf' ⟨f1, hf1mem⟩ cost ?_
    intro f hf
    obtain ⟨hfS, hfc⟩ := Finset.mem_filter.mp hf
    exact Finset.inf'_le cost (Finset.mem_filter.mpr ⟨hSF hfS, hfc⟩)

end RepresentativeFamily

end PathPairings

#print axioms PathPairings.common_coloring_const_iff_hasOneOrbit
#print axioms PathPairings.connected_unionGraph_iff_hasOneOrbit
#print axioms PathPairings.dotProduct_indicator_eq_one_iff
#print axioms PathPairings.dotProduct_indicator_eq_one_iff_connected
#print axioms PathPairings.exists_representative_family_sharp
#print axioms PathPairings.exists_representative_family
#print axioms PathPairings.exists_representative_family_minCost
