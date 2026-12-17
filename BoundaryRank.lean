import PathPairings

open scoped BigOperators

namespace BoundaryRank

section GraphConnectivity

variable {B : Type*}

/-- A compatible coloring gives the same color to the endpoints of each edge. -/
def respects (G : Finset (B × B)) (f : B → ZMod 2) : Prop :=
  ∀ e ∈ G, f e.1 = f e.2

instance decidableRespects (G : Finset (B × B)) (f : B → ZMod 2) :
    Decidable (respects G f) := by
  unfold respects
  infer_instance

/-- A boundary graph is connected if each compatible binary coloring is constant. -/
def connected (G : Finset (B × B)) : Prop :=
  ∀ f : B → ZMod 2, respects G f → ∀ i j : B, f i = f j

instance decidableConnected [Fintype B] [DecidableEq B] (G : Finset (B × B)) :
    Decidable (connected G) := by
  unfold connected
  infer_instance

/-- A coloring is compatible with a union if and only if it is compatible with each graph. -/
theorem respects_union [DecidableEq B] (G H : Finset (B × B)) (f : B → ZMod 2) :
    respects (G ∪ H) f ↔ respects G f ∧ respects H f := by
  constructor
  · intro h
    exact ⟨fun e he => h e (Finset.mem_union_left H he),
      fun e he => h e (Finset.mem_union_right G he)⟩
  · rintro ⟨hG, hH⟩ e he
    rcases Finset.mem_union.mp he with heG | heH
    · exact hG e heG
    · exact hH e heH

/-- Connectivity of a union graph is symmetric in its two parts. -/
theorem connected_union_comm [DecidableEq B] (G H : Finset (B × B)) :
    connected (G ∪ H) ↔ connected (H ∪ G) := by
  rw [Finset.union_comm]

/-- Each graph on an empty boundary is connected. -/
theorem connected_of_isEmpty [IsEmpty B] (G : Finset (B × B)) :
    connected G :=
  fun _ _ i => IsEmpty.elim ‹IsEmpty B› i

/-- The undirected simple graph of a boundary graph. -/
def toSimpleGraph (G : Finset (B × B)) : SimpleGraph B where
  Adj u v := u ≠ v ∧ ((u, v) ∈ G ∨ (v, u) ∈ G)
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

private lemma respects_const_on_walk {G : Finset (B × B)} {f : B → ZMod 2}
    (hf : respects G f) :
    ∀ {u v : B}, (toSimpleGraph G).Walk u v → f u = f v := by
  intro u v w
  induction w with
  | nil => rfl
  | @cons x y z hadj _ ih =>
    have hxy : f x = f y := by
      rcases hadj.2 with hxy | hyx
      · exact hf (x, y) hxy
      · exact (hf (y, x) hyx).symm
    exact hxy.trans ih

/-- A boundary graph is connected if and only if its simple graph is connected. -/
theorem connected_iff_simpleGraph_connected [Nonempty B] (G : Finset (B × B)) :
    connected G ↔ (toSimpleGraph G).Connected := by
  classical
  constructor
  · intro hconn
    refine SimpleGraph.Connected.mk fun u v => ?_
    let f : B → ZMod 2 := fun x => if (toSimpleGraph G).Reachable u x then 0 else 1
    have hresp : respects G f := by
      intro e he
      by_cases heq : e.1 = e.2
      · rw [heq]
      · have hadj : (toSimpleGraph G).Adj e.1 e.2 := ⟨heq, Or.inl he⟩
        have hiff : (toSimpleGraph G).Reachable u e.1 ↔ (toSimpleGraph G).Reachable u e.2 :=
          ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
        simp [f, hiff]
    have hfv : f u = f v := hconn f hresp u v
    have hfu : f u = 0 := by
      simp [f, SimpleGraph.Reachable.refl]
    rw [hfu] at hfv
    by_contra hnr
    have hfv1 : f v = 1 := by simp [f, hnr]
    rw [hfv1] at hfv
    exact zero_ne_one hfv
  · intro hsg f hf i j
    obtain ⟨w⟩ := hsg i j
    exact respects_const_on_walk hf w

/-- The `ZMod 2` subspace of rooted colorings that respect a boundary graph. -/
def invariantSubspace (b : B) (G : Finset (B × B)) : Submodule (ZMod 2) (B → ZMod 2) where
  carrier := { f : B → ZMod 2 | f b = 0 ∧ respects G f }
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hfb, hf⟩ ⟨hgb, hg⟩
    refine ⟨?_, ?_⟩
    · simp [hfb, hgb]
    · intro e he
      simp [hf e he, hg e he]
  smul_mem' := by
    rintro k f ⟨hfb, hf⟩
    refine ⟨?_, ?_⟩
    · simp [hfb]
    · intro e he
      simp [hf e he]

/-- The invariant subspace equals `⊥` if and only if the graph is connected. -/
theorem invariantSubspace_eq_bot_iff (b : B) (G : Finset (B × B)) :
    invariantSubspace b G = ⊥ ↔ connected G := by
  constructor
  · intro hbot f hf i j
    let g : B → ZMod 2 := fun x => f x - f b
    have hg : g ∈ invariantSubspace b G := by
      refine ⟨sub_self (f b), ?_⟩
      intro e he
      dsimp only [g]
      rw [hf e he]
    have hg0 : g = 0 := (Submodule.eq_bot_iff _).mp hbot g hg
    have hfi : f i = f b := sub_eq_zero.mp (congrFun hg0 i)
    have hfj : f j = f b := sub_eq_zero.mp (congrFun hg0 j)
    exact hfi.trans hfj.symm
  · intro hconn
    rw [Submodule.eq_bot_iff]
    intro f hf
    funext i
    exact (hconn f hf.2 i b).trans hf.1

end GraphConnectivity

section DotProductCharacterization

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Binary colorings of `B` that set the root vertex `b` to `0`. -/
abbrev RootedColoring (B : Type*) (b : B) :=
  { f : B → ZMod 2 // f b = 0 }

/-- Indicator vector of a boundary graph on rooted binary colorings. -/
def indicator (b : B) (G : Finset (B × B)) : RootedColoring B b → ZMod 2 :=
  fun f => if respects G f.1 then 1 else 0

/-- Number of rooted binary colorings on `B`. -/
theorem card_rootedColoring (b : B) :
    Fintype.card (RootedColoring B b) = 2 ^ (Fintype.card B - 1) := by
  let e : RootedColoring B b ≃ ({ i : B // i ≠ b } → ZMod 2) :=
    { toFun := fun f i => f.1 i.1
      invFun := fun g => ⟨fun i => if h : i = b then 0 else g ⟨i, h⟩, by simp⟩
      left_inv := by
        intro f
        ext i
        by_cases h : i = b
        · subst h
          simpa using f.2.symm
        · simp [h]
      right_inv := by
        intro g
        ext i
        simp [i.2] }
  have hne : Fintype.card { i : B // i ≠ b } = Fintype.card B - 1 := by
    rw [Fintype.card_subtype_compl (fun i : B => i = b)]
    have h1 : Fintype.card { i : B // i = b } = 1 := Fintype.card_unique
    rw [h1]
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, hne]

private lemma card_zmod2_submodule_eq_one_iff_eq_bot
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (W : Submodule (ZMod 2) V) [Fintype W] :
    (Fintype.card W : ZMod 2) = 1 ↔ W = ⊥ := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2]
  constructor
  · intro h
    cases hd : Module.finrank (ZMod 2) W with
    | zero =>
      haveI : Subsingleton W := (Module.finrank_zero_iff (R := ZMod 2) (M := W)).mp hd
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W) 0)
    | succ n =>
      rw [hd, zero_pow (Nat.succ_ne_zero n)] at h
      exact False.elim (zero_ne_one h)
  · intro hbot
    haveI : Subsingleton W :=
      ⟨fun x y => Subtype.ext (((Submodule.eq_bot_iff W).mp hbot x.1 x.2).trans
        ((Submodule.eq_bot_iff W).mp hbot y.1 y.2).symm)⟩
    have hd : Module.finrank (ZMod 2) W = 0 :=
      (Module.finrank_zero_iff (R := ZMod 2) (M := W)).mpr inferInstance
    rw [hd, pow_zero]

/-- Equivalence between rooted colorings that respect `G` and `H` and the invariant subspace of `G ∪ H`. -/
def commonRootedEquiv (b : B) (G H : Finset (B × B)) :
    { f : RootedColoring B b // respects G f.1 ∧ respects H f.1 } ≃
      invariantSubspace b (G ∪ H) where
  toFun f := ⟨f.1.1, f.1.2, (respects_union G H f.1.1).mpr f.2⟩
  invFun v := ⟨⟨v.1, v.2.1⟩, (respects_union G H v.1).mp v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `ZMod 2` dot product counts rooted colorings that respect `G ∪ H`. -/
theorem dotProduct_indicator_eq_card (b : B) (G H : Finset (B × B)) :
    dotProduct (indicator b G) (indicator b H) =
      (Nat.card (invariantSubspace b (G ∪ H)) : ZMod 2) := by
  classical
  have hterm :
      ∀ f : RootedColoring B b,
        indicator b G f * indicator b H f =
          if respects G f.1 ∧ respects H f.1 then (1 : ZMod 2) else 0 := by
    intro f
    by_cases hG : respects G f.1 <;> by_cases hH : respects H f.1 <;>
      simp [indicator, hG, hH]
  simp_rw [dotProduct, hterm]
  rw [Finset.sum_boole, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  congr 1
  exact Fintype.card_congr (commonRootedEquiv b G H)

/-- The `ZMod 2` dot product equals one if and only if `G ∪ H` is connected. -/
theorem dotProduct_indicator_eq_one_iff (b : B) (G H : Finset (B × B)) :
    dotProduct (indicator b G) (indicator b H) = 1 ↔ connected (G ∪ H) := by
  classical
  rw [dotProduct_indicator_eq_card, Nat.card_eq_fintype_card,
    card_zmod2_submodule_eq_one_iff_eq_bot, invariantSubspace_eq_bot_iff]

/-- The `ZMod 2` dot product is nonzero if and only if `G ∪ H` is connected. -/
theorem dotProduct_indicator_ne_zero_iff (b : B) (G H : Finset (B × B)) :
    dotProduct (indicator b G) (indicator b H) ≠ 0 ↔ connected (G ∪ H) := by
  rw [← dotProduct_indicator_eq_one_iff b G H]
  generalize dotProduct (indicator b G) (indicator b H) = x
  fin_cases x <;> simp

/-- The `ZMod 2` dot product equals zero if and only if `G ∪ H` is not connected. -/
theorem dotProduct_indicator_eq_zero_iff (b : B) (G H : Finset (B × B)) :
    dotProduct (indicator b G) (indicator b H) = 0 ↔ ¬ connected (G ∪ H) := by
  rw [← dotProduct_indicator_ne_zero_iff b G H, not_not]

/-- Indicator value of the `ZMod 2` dot product. -/
theorem dotProduct_indicator_eq_ite (b : B) (G H : Finset (B × B))
    [Decidable (connected (G ∪ H))] :
    dotProduct (indicator b G) (indicator b H) = if connected (G ∪ H) then 1 else 0 := by
  split_ifs with h
  · exact (dotProduct_indicator_eq_one_iff b G H).mpr h
  · exact (dotProduct_indicator_eq_zero_iff b G H).mpr h

end DotProductCharacterization

section RepresentativeFamily

/-- Weighted representative reduction for a linear compatibility test. -/
theorem exists_weighted_representative_linear
    {α K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (v : α → V) (c : α → ℝ) (R : Finset α) :
    ∃ R' ⊆ R,
      R'.card ≤ Module.finrank K V ∧
      ∀ L : V →ₗ[K] K, ∀ x ∈ R, L (v x) ≠ 0 →
        ∃ y ∈ R', L (v y) ≠ 0 ∧ c y ≤ c x := by
  classical
  obtain ⟨R', hR'R, hli, hspan⟩ :=
    PathPairings.exists_linearIndependent_cost_span (K := K) v c R
  refine ⟨R', hR'R, ?_, ?_⟩
  · have hle : Fintype.card R' ≤ Module.finrank K V :=
      LinearIndependent.fintype_card_le_finrank hli
    simpa [Fintype.card_coe] using hle
  · intro L x hxR hLx
    by_contra hnone
    push_neg at hnone
    have hker :
        Submodule.span K (v '' { y : α | y ∈ R' ∧ c y ≤ c x }) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨y, ⟨hyR', hcy⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      by_contra hLy
      exact (not_le.mpr (hnone y hyR' hLy)) hcy
    exact hLx (LinearMap.mem_ker.mp (hker (hspan x hxR)))

/-- Each weighted family of boundary graphs has a representative family of size at most `2 ^ (Fintype.card B - 1)`. -/
theorem exists_representative_family
    {B α : Type*} [Fintype B] [DecidableEq B]
    (G : α → Finset (B × B)) (c : α → ℝ) (R : Finset α) :
    ∃ R' ⊆ R,
      R'.card ≤ 2 ^ (Fintype.card B - 1) ∧
      ∀ H : Finset (B × B), ∀ x ∈ R, connected (G x ∪ H) →
        ∃ y ∈ R', connected (G y ∪ H) ∧ c y ≤ c x := by
  rcases isEmpty_or_nonempty B with hEmpty | hNonempty
  · rcases R.eq_empty_or_nonempty with rfl | hR
    · refine ⟨∅, Finset.Subset.refl _, by simp, ?_⟩
      intro _ x hx
      exact False.elim (Finset.not_mem_empty x hx)
    · obtain ⟨m, hmR, hmin⟩ := Finset.exists_min_image R c hR
      refine ⟨{m}, Finset.singleton_subset_iff.mpr hmR, ?_, ?_⟩
      · simp [Fintype.card_eq_zero]
      · intro H x hxR _
        exact ⟨m, Finset.mem_singleton_self m, connected_of_isEmpty (G m ∪ H), hmin x hxR⟩
  · obtain ⟨b⟩ := hNonempty
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨R', hR'R, hcard, hrep⟩ :=
      exists_weighted_representative_linear
        (K := ZMod 2) (V := RootedColoring B b → ZMod 2) (fun x => indicator b (G x)) c R
    refine ⟨R', hR'R, ?_, ?_⟩
    · simpa [Module.finrank_pi, card_rootedColoring] using hcard
    · intro H x hxR hconn
      let L : (RootedColoring B b → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun u => dotProduct u (indicator b H)
          map_add' := fun u w => add_dotProduct u w (indicator b H)
          map_smul' := fun k u => smul_dotProduct k u (indicator b H) }
      have hLx : L (indicator b (G x)) ≠ 0 :=
        (dotProduct_indicator_ne_zero_iff b (G x) H).mpr hconn
      obtain ⟨y, hyR', hLy, hcy⟩ := hrep L x hxR hLx
      exact ⟨y, hyR', (dotProduct_indicator_ne_zero_iff b (G y) H).mp hLy, hcy⟩

/-- Representative-family reduction that keeps the minimum connected cost for each exterior graph. -/
theorem exists_representative_family_minCost
    {B α : Type*} [Fintype B] [DecidableEq B]
    (G : α → Finset (B × B)) (c : α → ℝ) (R : Finset α) :
    ∃ R' ⊆ R,
      R'.card ≤ 2 ^ (Fintype.card B - 1) ∧
      ∀ (H : Finset (B × B)) [DecidablePred (fun x => connected (G x ∪ H))]
        (hR : (R.filter (fun x => connected (G x ∪ H))).Nonempty),
        ∃ hR' : (R'.filter (fun x => connected (G x ∪ H))).Nonempty,
          (R'.filter (fun x => connected (G x ∪ H))).inf' hR' c =
          (R.filter (fun x => connected (G x ∪ H))).inf' hR c := by
  obtain ⟨R', hR'R, hcard, hrep⟩ := exists_representative_family G c R
  refine ⟨R', hR'R, hcard, ?_⟩
  intro H _ hR
  obtain ⟨x0, hx0, hx0min⟩ :=
    Finset.exists_min_image (R.filter (fun x => connected (G x ∪ H))) c hR
  obtain ⟨hx0R, hx0c⟩ := Finset.mem_filter.mp hx0
  obtain ⟨y, hyR', hyc, hyle⟩ := hrep H x0 hx0R hx0c
  have hymem : y ∈ R'.filter (fun x => connected (G x ∪ H)) :=
    Finset.mem_filter.mpr ⟨hyR', hyc⟩
  refine ⟨⟨y, hymem⟩, le_antisymm ?_ ?_⟩
  · calc
      (R'.filter (fun x => connected (G x ∪ H))).inf' ⟨y, hymem⟩ c ≤ c y :=
        Finset.inf'_le c hymem
      _ ≤ c x0 := hyle
      _ ≤ (R.filter (fun x => connected (G x ∪ H))).inf' hR c :=
        Finset.le_inf' hR c (fun x hx => hx0min x hx)
  · refine Finset.le_inf' ⟨y, hymem⟩ c ?_
    intro x hx
    obtain ⟨hxR', hxc⟩ := Finset.mem_filter.mp hx
    exact Finset.inf'_le c (Finset.mem_filter.mpr ⟨hR'R hxR', hxc⟩)

/-- The bound `2 ^ (Fintype.card B - 1)` is exact for weighted families of star graphs. -/
theorem representative_family_bound_sharp
    {B : Type*} [Fintype B] [DecidableEq B] (b : B) :
    let R : Finset (Finset B) := (Finset.univ.erase b).powerset
    let G : Finset B → Finset (B × B) := fun S => S.image (fun x => (b, x))
    let c : Finset B → ℝ := fun S => (S.card : ℝ)
    R.card = 2 ^ (Fintype.card B - 1) ∧
    ∀ R' ⊆ R,
      (∀ H : Finset (B × B), ∀ S ∈ R, connected (G S ∪ H) →
        ∃ S' ∈ R', connected (G S' ∪ H) ∧ c S' ≤ c S) →
      R' = R ∧ R'.card = 2 ^ (Fintype.card B - 1) := by
  dsimp only
  set U : Finset B := Finset.univ.erase b
  set R : Finset (Finset B) := U.powerset
  let G : Finset B → Finset (B × B) := fun S => S.image (fun x => (b, x))
  let c : Finset B → ℝ := fun S => (S.card : ℝ)
  have hRcard : R.card = 2 ^ (Fintype.card B - 1) := by
    rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
  refine ⟨hRcard, ?_⟩
  intro R' hR'R hrep
  have hRR' : R ⊆ R' := by
    intro S hSR
    have hSU : S ⊆ U := Finset.mem_powerset.mp hSR
    let T : Finset B := U \ S
    have hconnST : connected (G S ∪ G T) := by
      intro f hf i j
      have hconst : ∀ x : B, f x = f b := by
        intro x
        by_cases hxb : x = b
        · rw [hxb]
        · have hxU : x ∈ U := Finset.mem_erase.mpr ⟨hxb, Finset.mem_univ x⟩
          by_cases hxS : x ∈ S
          · exact (hf (b, x) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxS))).symm
          · have hxT : x ∈ T := Finset.mem_sdiff.mpr ⟨hxU, hxS⟩
            exact (hf (b, x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxT))).symm
      exact (hconst i).trans (hconst j).symm
    obtain ⟨S', hS'R', hconnS'T, hcardle⟩ := hrep (G T) S hSR hconnST
    have hSS' : S ⊆ S' := by
      intro x hxS
      by_contra hxS'
      have hxb : x ≠ b := (Finset.mem_erase.mp (hSU hxS)).1
      have hxT : x ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hxS
      let f : B → ZMod 2 := fun u => if u = x then 1 else 0
      have hresp : respects (G S' ∪ G T) f := by
        intro e he
        rcases Finset.mem_union.mp he with heS' | heT
        · rcases Finset.mem_image.mp heS' with ⟨y, hyS', rfl⟩
          have hyx : y ≠ x := fun h => hxS' (h ▸ hyS')
          simp [f, hxb.symm, hyx]
        · rcases Finset.mem_image.mp heT with ⟨y, hyT, rfl⟩
          have hyx : y ≠ x := fun h => hxT (h ▸ hyT)
          simp [f, hxb.symm, hyx]
      have hfx : f x = f b := hconnS'T f hresp x b
      simp [f, hxb.symm] at hfx
    have hcardNat : S'.card ≤ S.card := by exact_mod_cast hcardle
    have hEq : S = S' := Finset.eq_of_subset_of_card_le hSS' hcardNat
    exact hEq ▸ hS'R'
  have hEq : R' = R := Finset.Subset.antisymm hR'R hRR'
  exact ⟨hEq, hEq ▸ hRcard⟩

end RepresentativeFamily

end BoundaryRank

#print axioms BoundaryRank.connected_iff_simpleGraph_connected
#print axioms BoundaryRank.invariantSubspace_eq_bot_iff
#print axioms BoundaryRank.card_rootedColoring
#print axioms BoundaryRank.dotProduct_indicator_eq_card
#print axioms BoundaryRank.dotProduct_indicator_eq_one_iff
#print axioms BoundaryRank.dotProduct_indicator_eq_zero_iff
#print axioms BoundaryRank.dotProduct_indicator_eq_ite
#print axioms BoundaryRank.exists_weighted_representative_linear
#print axioms BoundaryRank.exists_representative_family
#print axioms BoundaryRank.exists_representative_family_minCost
#print axioms BoundaryRank.representative_family_bound_sharp
