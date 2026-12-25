import EvenComponents

/-!
# Binary cycle count

The incidence map sends vertex labels in `ZMod 2` to edge differences on `univ \ D`.
A function is in the kernel if and only if it is constant on each component.
The binary flows are the annihilator of its range.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

private def incMap (g : E → V × V) (D : Finset E) :
    (V → ZMod 2) →ₗ[ZMod 2] (↥(univ \ D) → ZMod 2) where
  toFun f e := Binary.diff g f e.1
  map_add' f₁ f₂ := by
    ext e
    simp [Binary.diff]
    ring
  map_smul' c f := by
    ext e
    simp [Binary.diff, mul_sub]

private lemma zmod2_eq_of_decide_eq {a b : ZMod 2}
    (h : decide (a = 0) = decide (b = 0)) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma ker_eq_of_paths {f : V → ZMod 2} (hf : f ∈ LinearMap.ker (incMap g D))
    {u v : V} (huv : (paths g (univ \ D) univ).r u v) : f u = f v := by
  apply zmod2_eq_of_decide_eq
  refine huv (fun w => decide (f w = 0)) fun e he => ?_
  have he' : e ∈ univ \ D := (mem_inter.mp he).1
  have hdiff : f (g e).1 - f (g e).2 = 0 := by
    simpa [incMap, Binary.diff] using congrFun (LinearMap.mem_ker.mp hf) ⟨e, he'⟩
  dsimp only
  rw [sub_eq_zero.mp hdiff]

private lemma part_eq_of_mem_sdiff {e : E} (he : e ∈ univ \ D) :
    (clusters g (univ \ D) univ).part (g e).1 = (clusters g (univ \ D) univ).part (g e).2 := by
  set P := clusters g (univ \ D) univ
  have hmem : (g e).2 ∈ P.part (g e).1 := by
    rw [mem_part]
    refine ⟨mem_univ _, mem_univ _, fun b hb => ?_⟩
    exact hb e (mem_inter.mpr ⟨he, by simp⟩)
  exact P.eq_of_mem_parts (P.part_mem.mpr (mem_univ _)) (P.part_mem.mpr (mem_univ _))
    hmem (P.mem_part_self.mpr (mem_univ _))

private def kerEquiv (g : E → V × V) (D : Finset E) :
    (↥(clusters g (univ \ D) univ).parts → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker (incMap g D) where
  toFun c :=
    ⟨fun v => c ⟨(clusters g (univ \ D) univ).part v,
      (clusters g (univ \ D) univ).part_mem.mpr (mem_univ v)⟩, by
      rw [LinearMap.mem_ker]
      ext e
      simp [incMap, Binary.diff, part_eq_of_mem_sdiff e.2]⟩
  map_add' c₁ c₂ := by
    ext v
    rfl
  map_smul' a c := by
    ext v
    rfl
  invFun f p := f.1 ((clusters g (univ \ D) univ).nonempty_of_mem_parts p.2).choose
  left_inv c := by
    ext p
    let P := clusters g (univ \ D) univ
    have hv : (P.nonempty_of_mem_parts p.2).choose ∈ p.1 :=
      (P.nonempty_of_mem_parts p.2).choose_spec
    have hp : P.part (P.nonempty_of_mem_parts p.2).choose = p.1 :=
      P.eq_of_mem_parts (P.part_mem.mpr (mem_univ _)) p.2 (P.mem_part_self.mpr (mem_univ _)) hv
    exact congrArg c (Subtype.ext hp)
  right_inv f := by
    ext v
    set P := clusters g (univ \ D) univ
    have hmem : (P.nonempty_of_mem_parts (P.part_mem.mpr (mem_univ v))).choose ∈ P.part v :=
      (P.nonempty_of_mem_parts (P.part_mem.mpr (mem_univ v))).choose_spec
    exact (ker_eq_of_paths f.2 (mem_part.mp hmem).2.2).symm

/-- A union of edge sets imposes the constraints of each set on vertex labels. -/
theorem component_spaces (g : E → V × V) :
    ∃ T : Finset E → Submodule (ZMod 2) (V → ZMod 2),
      (∀ S, Module.finrank (ZMod 2) ↥(T S) = (clusters g S univ).parts.card) ∧
      (∀ f S, f ∈ T S ↔ ∀ e ∈ S, Binary.diff g f e = 0) ∧
      ∀ S U, T (S ∪ U) = T S ⊓ T U := by
  let T (S : Finset E) := LinearMap.ker (incMap g Sᶜ)
  have hm (f : V → ZMod 2) (L : Finset E) :
      f ∈ T L ↔ ∀ e ∈ L, Binary.diff g f e = 0 := by
    dsimp only [T]
    rw [LinearMap.mem_ker]
    exact ⟨fun h e he => congrFun h ⟨e,by simpa using he⟩,
      fun h => funext fun e => h e.1 (by simpa using e.2)⟩
  refine ⟨T, fun S => ?_, hm, fun S U => ?_⟩
  · dsimp only [T]
    rw [← (kerEquiv g Sᶜ).finrank_eq, Module.finrank_pi, Fintype.card_coe]
    simp
  · ext f
    simp [Submodule.mem_inf, hm, or_imp, forall_and]

private def toDual (D : Finset E) (x : E → ZMod 2) :
    Module.Dual (ZMod 2) (↥(univ \ D) → ZMod 2) where
  toFun y := ∑ e : ↥(univ \ D), x e.1 * y e
  map_add' y₁ y₂ := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring

private def ofDual (D : Finset E) (φ : Module.Dual (ZMod 2) (↥(univ \ D) → ZMod 2)) :
    E → ZMod 2 :=
  fun e => if h : e ∈ univ \ D then φ (Pi.single ⟨e, h⟩ 1) else 0

private lemma sum_eq_sum_sdiff (D : Finset E) {x : E → ZMod 2} (hx : ∀ e ∈ D, x e = 0)
    (y : E → ZMod 2) :
    ∑ e : E, x e * y e = ∑ e : ↥(univ \ D), x e.1 * y e.1 := by
  rw [Finset.sum_coe_sort (univ \ D) (fun e => x e * y e)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
  have hD : e ∈ D := by simpa using he
  simp [hx e hD]

private lemma dual_apply_eq (D : Finset E) (φ : Module.Dual (ZMod 2) (↥(univ \ D) → ZMod 2))
    (y : ↥(univ \ D) → ZMod 2) :
    φ y = ∑ e : ↥(univ \ D), ofDual D φ e.1 * y e := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hsingle : (Pi.single e (y e) : ↥(univ \ D) → ZMod 2) =
      y e • (Pi.single e 1 : ↥(univ \ D) → ZMod 2) := by
    ext e'
    by_cases h : e' = e <;> simp [Pi.single_apply, h]
  rw [hsingle, map_smul, smul_eq_mul, mul_comm, ofDual, dif_pos e.2]

omit [DecidableEq V] in
/-- An even number of marks on each component gives an edge subset with those marks as its boundary. -/
theorem marked_boundary (D : Finset E) (z : V → ZMod 2)
    (hz : ∀ u, (∀ e ∈ univ \ D, Binary.diff g u e = 0) → ∑ v, z v * u v = 0) :
    ∃ y : E → ZMod 2, (∀ e ∈ D, y e = 0) ∧
      ∀ u, (∑ e, y e * Binary.diff g u e) = ∑ v, z v * u v := by
  let L : Module.Dual (ZMod 2) (V → ZMod 2) :=
    { toFun := dotProduct z
      map_add' := dotProduct_add z
      map_smul' := fun c u => dotProduct_smul c z u }
  have hL : L ∈ LinearMap.range (incMap g D).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro u hu
    exact hz u fun e he => congrFun (LinearMap.mem_ker.mp hu) ⟨e, he⟩
  obtain ⟨φ, hφ⟩ := hL
  have hD : ∀ e ∈ D, ofDual D φ e = 0 := by
    intro e he
    simp [ofDual, he]
  refine ⟨ofDual D φ, hD, fun u => ?_⟩
  rw [sum_eq_sum_sdiff D hD]
  exact (dual_apply_eq D φ (incMap g D u)).symm.trans (DFunLike.congr_fun hφ u)

#print axioms marked_boundary

private def annEquiv (g : E → V × V) (D : Finset E) :
    {x : E → ZMod 2 // x ∈ univ.filter fun x : E → ZMod 2 =>
      (∀ f : V → ZMod 2, ∑ e, x e * Binary.diff g f e = 0) ∧ ∀ e ∈ D, x e = 0} ≃
    ↥(LinearMap.range (incMap g D)).dualAnnihilator where
  toFun x := ⟨toDual D x.1, by
    have hx := (mem_filter.mp x.2).2
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨f, rfl⟩
    change ∑ e : ↥(univ \ D), x.1 e.1 * Binary.diff g f e.1 = 0
    rw [← sum_eq_sum_sdiff D hx.2]
    exact hx.1 f⟩
  invFun φ := ⟨ofDual D φ.1, by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro f
      rw [sum_eq_sum_sdiff D (fun e he => by simp [ofDual, he])]
      change ∑ e : ↥(univ \ D), ofDual D φ.1 e.1 * incMap g D f e = 0
      rw [← dual_apply_eq D φ.1 (incMap g D f)]
      exact (Submodule.mem_dualAnnihilator _).mp φ.2 _ ⟨f, rfl⟩
    · intro e he
      simp [ofDual, he]⟩
  left_inv x := by
    ext e
    have hx := (mem_filter.mp x.2).2.2
    by_cases h : e ∈ univ \ D
    · simp [ofDual, h, toDual, Pi.single_apply]
    · have hD : e ∈ D := by simpa using h
      simp [ofDual, h, hx e hD]
  right_inv φ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    exact (dual_apply_eq D φ.1 y).symm

theorem binary_count (g : E → V × V) (D : Finset E) :
    (univ.filter fun x : E → ZMod 2 => (∀ f : V → ZMod 2, ∑ e, x e * Binary.diff g f e = 0) ∧
      ∀ e ∈ D, x e = 0).card * 2 ^ (Fintype.card V) =
      2 ^ ((univ \ D).card + (clusters g (univ \ D) univ).parts.card) := by
  let e := annEquiv g D
  letI : Fintype ↥(LinearMap.range (incMap g D)).dualAnnihilator := Fintype.ofEquiv _ e
  have hcard :
      (univ.filter fun x : E → ZMod 2 =>
        (∀ f : V → ZMod 2, ∑ e, x e * Binary.diff g f e = 0) ∧ ∀ e ∈ D, x e = 0).card =
      2 ^ Module.finrank (ZMod 2) ↥(LinearMap.range (incMap g D)).dualAnnihilator := by
    rw [← Fintype.card_coe, Fintype.card_congr e, Module.card_eq_pow_finrank (K := ZMod 2),
      ZMod.card]
  have hker :
      Module.finrank (ZMod 2) ↥(LinearMap.ker (incMap g D)) =
      (clusters g (univ \ D) univ).parts.card := by
    rw [← (kerEquiv g D).finrank_eq, Module.finrank_pi, Fintype.card_coe]
  have hrk := LinearMap.finrank_range_add_finrank_ker (incMap g D)
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (incMap g D))
  rw [Module.finrank_pi] at hrk
  rw [Module.finrank_pi, Fintype.card_coe] at hann
  rw [hcard, ← pow_add]
  congr 1
  omega

#print axioms binary_count

end
end RailBridge.Uniform

/-!
# Binary cycle law

Count the binary flows that are zero on a specified set of edges.
Their fraction gives the probability in `VoidLaw`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

def selected (x : E → ZMod 2) : Finset E := univ.filter fun e => x e ≠ 0

def allCycles (g : E → V × V) : Finset (E → ZMod 2) := by
  classical
  exact univ.filter (Binary.Flow g)

def cycleWeight (g : E → V × V) (X : Finset E) : ℝ :=
  ((allCycles g).filter fun x => selected x = X).card / ((allCycles g).card : ℝ)

omit [Fintype V] [DecidableEq V] in
theorem sum_cycleWeight_mul (g : E → V × V) (F : Finset E → ℝ) :
    ∑ X : Finset E, cycleWeight g X * F X =
      (∑ x ∈ allCycles g, F (selected x)) / ((allCycles g).card : ℝ) := by
  simp_rw [cycleWeight, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  calc
    ∑ X : Finset E, (((allCycles g).filter fun x => selected x = X).card : ℝ) * F X
      = ∑ X : Finset E, ∑ x ∈ (allCycles g).filter (fun x => selected x = X), F (selected x) := by
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = ∑ x ∈ allCycles g, F (selected x) :=
          Finset.sum_fiberwise (allCycles g) selected (fun x => F (selected x))

omit [Fintype V] [DecidableEq V] in
theorem card_allCycles_pos (g : E → V × V) : 0 < (allCycles g).card := by
  refine Finset.card_pos.mpr ⟨0, ?_⟩
  simp [allCycles, Binary.Flow]

theorem filter_disjoint_card (g : E → V × V) (D : Finset E) :
    ((allCycles g).filter fun x => Disjoint (selected x) D).card =
      (univ.filter fun x : E → ZMod 2 =>
        (∀ f : V → ZMod 2, ∑ e, x e * Binary.diff g f e = 0) ∧ ∀ e ∈ D, x e = 0).card := by
  congr 1
  ext x
  simp only [allCycles, mem_filter, mem_univ, true_and, Binary.Flow, selected, disjoint_left]
  constructor
  · rintro ⟨hflow, hdisj⟩
    exact ⟨hflow, fun e heD => by_contra fun hne => hdisj hne heD⟩
  · rintro ⟨hflow, hzero⟩
    exact ⟨hflow, fun e he heD => he (hzero e heD)⟩

theorem cycle_law [Nonempty V] (hg : Joins g univ univ) :
    VoidLaw g (cycleWeight g) := by
  have hpos : (0 : ℝ) < ((allCycles g).card : ℝ) := Nat.cast_pos.mpr (card_allCycles_pos g)
  have hne : ((allCycles g).card : ℝ) ≠ 0 := ne_of_gt hpos
  refine ⟨fun X => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, ?_⟩
  · calc
      ∑ X : Finset E, cycleWeight g X = ∑ X : Finset E, cycleWeight g X * 1 := by simp
      _ = (∑ _x ∈ allCycles g, (1 : ℝ)) / ((allCycles g).card : ℝ) :=
            sum_cycleWeight_mul g (fun _ => 1)
      _ = 1 := by simp [hne]
  · intro D _
    have hmass :
        mass (cycleWeight g) (fun X => Disjoint X D) =
          (((allCycles g).filter fun x => Disjoint (selected x) D).card : ℝ) /
            ((allCycles g).card : ℝ) := by
      calc
        mass (cycleWeight g) (fun X => Disjoint X D)
          = ∑ X : Finset E, cycleWeight g X * (if Disjoint X D then (1 : ℝ) else 0) := by
              unfold mass
              refine Finset.sum_congr rfl fun X _ => ?_
              by_cases h : Disjoint X D <;> simp [h]
        _ = (∑ x ∈ allCycles g, if Disjoint (selected x) D then (1 : ℝ) else 0) /
              ((allCycles g).card : ℝ) := sum_cycleWeight_mul g _
        _ = (((allCycles g).filter fun x => Disjoint (selected x) D).card : ℝ) /
              ((allCycles g).card : ℝ) := by simp [Finset.sum_boole]
    rw [hmass]
    have hD := binary_count g D
    rw [← filter_disjoint_card g D] at hD
    have h0 := binary_count g ∅
    have h0card :
        (univ.filter fun x : E → ZMod 2 =>
          (∀ f : V → ZMod 2, ∑ e, x e * Binary.diff g f e = 0) ∧
            ∀ e ∈ (∅ : Finset E), x e = 0).card = (allCycles g).card := by
      simpa using (filter_disjoint_card g ∅).symm
    have hparts : (clusters g univ univ).parts.card = 1 :=
      (joins_iff Finset.univ_nonempty).mp hg
    rw [h0card, sdiff_empty, hparts] at h0
    have hnat :
        ((allCycles g).filter fun x => Disjoint (selected x) D).card * 2 ^ (D.card + 1) =
          2 ^ (clusters g (univ \ D) univ).parts.card * (allCycles g).card := by
      apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ Fintype.card V)
      calc
        ((allCycles g).filter fun x => Disjoint (selected x) D).card * 2 ^ (D.card + 1) *
            2 ^ Fintype.card V
          = ((allCycles g).filter fun x => Disjoint (selected x) D).card * 2 ^ Fintype.card V *
              2 ^ (D.card + 1) := by ring
        _ = 2 ^ ((univ \ D).card + (clusters g (univ \ D) univ).parts.card) *
              2 ^ (D.card + 1) := by rw [hD]
        _ = 2 ^ ((clusters g (univ \ D) univ).parts.card + ((univ : Finset E).card + 1)) := by
              rw [← pow_add]
              congr 1
              have hsub : (univ \ D).card + D.card = (univ : Finset E).card :=
                Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
              omega
        _ = 2 ^ (clusters g (univ \ D) univ).parts.card * 2 ^ ((univ : Finset E).card + 1) := by
              rw [pow_add]
        _ = 2 ^ (clusters g (univ \ D) univ).parts.card *
              ((allCycles g).card * 2 ^ Fintype.card V) := by rw [← h0]
        _ = 2 ^ (clusters g (univ \ D) univ).parts.card * (allCycles g).card *
              2 ^ Fintype.card V := by ring
    rw [div_eq_div_iff hne (by positivity)]
    exact_mod_cast hnat

omit [Fintype V] in
theorem cycle_average (g : E → V × V) (U : Finset V) :
    excess g (cycleWeight g) U =
      (∑ x ∈ allCycles g, (((clusters g (selected x) U).parts.card : ℝ) - 1)) /
        ((allCycles g).card : ℝ) :=
  sum_cycleWeight_mul g fun X => ((clusters g X U).parts.card : ℝ) - 1

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.cycle_law
#print axioms RailBridge.Uniform.cycle_average
