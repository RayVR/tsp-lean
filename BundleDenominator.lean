import ArmOrder
import PortSplitWeight
import PortHalfRound
import UnionRigid
import StrictBundles
import FourInterpolate

/-!
# Uniform denominators from one tight block pair

An extreme point `x` has tight suffix cuts on each finite ordered block.
A tight pair and its complement are the only possible tight unions with two or more blocks on each side.
Use two opposite objectives to bound the weight between the two blocks.
The two half-integral tables have the same degree and suffix equations as `x`.
Their weights between the two blocks lie in `{0, 1/2, 1}` and `{1, 3/2, 2}`.

An affine combination with weight one between the blocks preserves all tight unions.
Rigidity identifies this combination with `x`.
The possible coefficients give a common denominator of four or six.
-/

open scoped BigOperators

namespace TightChain

open Finset FractionalCuts

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Show that the pair objective on a symmetric matrix is equal to `s * bundleMass z i j`. -/
theorem objective_bundle_pair
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {z : (Σ i, W i) → (Σ i, W i) → ℝ} (hz : ∀ u v, z u v = z v u)
    {i j : I} (hij : i ≠ j) (s : ℝ) :
    objective (fun u v : Σ k, W k => if u.1 = i ∧ v.1 = j ∨ u.1 = j ∧ v.1 = i then s else 0) z =
      s * bundleMass z i j := by
  unfold objective
  have hsym_mass : bundleMass z j i = bundleMass z i j := by
    unfold bundleMass
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hz ⟨j, u⟩ ⟨i, v⟩
  have hsum :
      (∑ u : Σ k, W k, ∑ v : Σ k, W k,
        (if u.1 = i ∧ v.1 = j ∨ u.1 = j ∧ v.1 = i then s else 0) * z u v) =
        s * bundleMass z i j + s * bundleMass z j i := by
    simp_rw [Fintype.sum_sigma]
    dsimp only
    have hsub :
        (∑ k : I, ∑ a : W k, ∑ l : I, ∑ b : W l,
          (if k = i ∧ l = j ∨ k = j ∧ l = i then s else 0) * z ⟨k, a⟩ ⟨l, b⟩) =
        ∑ k ∈ ({i, j} : Finset I), ∑ a : W k, ∑ l : I, ∑ b : W l,
          (if k = i ∧ l = j ∨ k = j ∧ l = i then s else 0) * z ⟨k, a⟩ ⟨l, b⟩ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun l _ =>
        Finset.sum_eq_zero fun b _ => ?_
      simp [hk.1, hk.2]
    rw [hsub, Finset.sum_pair hij]
    congr 1
    · unfold bundleMass
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp
      · intro l _ hlj
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [hlj, hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · unfold bundleMass
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp
      · intro l _ hli
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [hli, hij.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  rw [hsum, hsym_mass]
  ring

section Bracket

variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
variable {x : (Σ i, W i) → (Σ i, W i) → ℝ}

/-- Show that a subtour feasible point `x` with tight suffix cuts gives a half-integral matrix `y`.
The matrix `y` keeps symmetry, zero diagonal, row sum `2`, zero entries of `x`, and tight suffix cuts.
It also gives `s * bundleMass y i j ≤ s * bundleMass x i j` for each real number `s`. -/
theorem bundle_bracket
    (hx : SubtourFeasible x)
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (i j : I) (hij : i ≠ j) (s : ℝ) :
    ∃ y : (Σ k, W k) → (Σ k, W k) → ℝ,
      (∀ u v, y u v = y v u) ∧
      (∀ v, y v v = 0) ∧
      (∀ u v, 0 ≤ y u v) ∧
      (∀ v, ∑ w, y v w = 2) ∧
      (∀ u v, x u v = 0 → y u v = 0) ∧
      (∀ k (w : W k), cutWeight y
        ((univ.filter fun t : W k => w ≤ t).image (Sigma.mk k : W k → Σ l, W l)) = 2) ∧
      (∀ u v, ∃ n : ℕ, 2 * y u v = n) ∧
      s * bundleMass y i j ≤ s * bundleMass x i j := by
  obtain ⟨_, hb, hn, hr, hp, hu⟩ :=
    exists_port_split x armUp hx.symm hx.nonneg hx.row_sum (armUp_hout_of_tight_suffixes hx ht)
  let c : (Σ k, W k) → (Σ k, W k) → ℝ := fun u v =>
    if u.1 = i ∧ v.1 = j ∨ u.1 = j ∧ v.1 = i then s else 0
  have hc : ∀ u v, c u v = c v u := by
    intro u v
    dsimp only [c]
    refine if_congr ?_ rfl rfl
    exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
      fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
  obtain ⟨y, hy, hd, hnn, hr', hu', hh, hz, hobj⟩ :=
    half_of_port_split (c := c) hx.diag_zero hc hb hn hr hp hu
  rw [objective_bundle_pair hy hij s, objective_bundle_pair hx.symm hij s] at hobj
  exact ⟨y, hy, hd, hnn, hr', hz, tight_suffixes_of_armUp_hout hy hd hr' hu', hh, hobj⟩

end Bracket

#print axioms objective_bundle_pair
#print axioms bundle_bracket

variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]

/-- A combination with weight one between the two blocks equals the extreme point.
The pair and its complement cover the tight unions with two or more blocks on each side.
Each table is symmetric with diagonal `0`, row sum `2`, the same zero entries, and tight suffix cuts. -/
theorem bundle_interpolate
    {x a b : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    {i j : I} (hij : i ≠ j)
    (hpair : cutWeight x (armUnion W {i, j}) = 2)
    (huniq : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      cutWeight x (armUnion W S) = 2 → S = {i, j} ∨ Sᶜ = {i, j})
    (hasym : ∀ u v, a u v = a v u)
    (hadiag : ∀ v, a v v = 0)
    (harow : ∀ v, ∑ w, a v w = 2)
    (hazero : ∀ u v, x u v = 0 → a u v = 0)
    (hat : ∀ k (w : W k), cutWeight a
      ((univ.filter fun t : W k => w ≤ t).image (Sigma.mk k : W k → Σ m, W m)) = 2)
    (hbsym : ∀ u v, b u v = b v u)
    (hbdiag : ∀ v, b v v = 0)
    (hbrow : ∀ v, ∑ w, b v w = 2)
    (hbzero : ∀ u v, x u v = 0 → b u v = 0)
    (hbt : ∀ k (w : W k), cutWeight b
      ((univ.filter fun t : W k => w ≤ t).image (Sigma.mk k : W k → Σ m, W m)) = 2)
    {r s : ℝ} (hsum : r + s = 1)
    (hm : r * bundleMass a i j + s * bundleMass b i j = 1) :
    ∀ u v, x u v = r * a u v + s * b u v := by
  have hr : r = 1 - s := by linarith
  let y : (Σ k, W k) → (Σ k, W k) → ℝ := affinePoint a b s
  have hysym : ∀ u v, y u v = y v u := affinePoint_symm hasym hbsym s
  have hydiag : ∀ v, y v v = 0 := affinePoint_diag_zero hadiag hbdiag s
  have hyrow : ∀ v, ∑ w, y v w = 2 := affinePoint_row_sum harow hbrow s
  have hyzero : ∀ u v, x u v = 0 → y u v = 0 := fun u v h0 => by
    simp [y, affinePoint, hazero u v h0, hbzero u v h0]
  have hyt : ∀ k (w : W k), cutWeight y
      ((univ.filter fun t : W k => w ≤ t).image (Sigma.mk k : W k → Σ m, W m)) = 2 := by
    intro k w
    rw [cutWeight_affinePoint, hat k w, hbt k w]
    ring
  have hbm : bundleMass y i j = 1 := by
    rw [← crossWeight_armUnion_singleton, crossWeight_affinePoint,
      crossWeight_armUnion_singleton, crossWeight_armUnion_singleton, ← hr]
    exact hm
  have hypair : cutWeight y (armUnion W {i, j}) = cutWeight x (armUnion W {i, j}) := by
    have heq := cutWeight_armUnion_pair hysym hij
    have hi := cutWeight_armUnion_singleton i (hyt i)
    have hj := cutWeight_armUnion_singleton j (hyt j)
    linarith
  have htight : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      cutWeight x (armUnion W S) = 2 → cutWeight y (armUnion W S) = 2 := by
    intro S hS hSc hcut
    rcases huniq S hS hSc hcut with hs | hs
    · rw [hs, hypair]
      exact hpair
    · rw [← cutWeight_compl hysym (armUnion W S), armUnion_compl, hs, hypair]
      exact hpair
  have hyx : y = x := tight_union_rigid hx ht htight hysym hydiag hyrow hyzero hyt
  intro u v
  rw [← hyx]
  simp [y, affinePoint, hr]

#print axioms bundle_interpolate

/-- The extreme point is `(a + b) / 2` or `(a + 2 * b) / 3`.
Each half-integral table is symmetric with diagonal `0`, nonnegative entries, and row sum `2`.
Each table has entry `0` where `x` has entry `0`, and each table has tight suffix cuts. -/
theorem single_pair_interpolation
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    {i j : I} (hij : i ≠ j)
    (hpair : cutWeight x (armUnion W {i, j}) = 2)
    (huniq : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      cutWeight x (armUnion W S) = 2 → S = {i, j} ∨ Sᶜ = {i, j}) :
    ∃ a b : (Σ k, W k) → (Σ k, W k) → ℝ,
      (∀ u v, a u v = a v u) ∧
      (∀ v, a v v = 0) ∧
      (∀ u v, 0 ≤ a u v) ∧
      (∀ v, ∑ w, a v w = 2) ∧
      (∀ u v, x u v = 0 → a u v = 0) ∧
      (∀ k (w : W k), cutWeight a
        ((univ.filter fun t : W k => w ≤ t).image (Sigma.mk k : W k → Σ m, W m)) = 2) ∧
      (∀ u v, ∃ n : ℕ, 2 * a u v = n) ∧
      (∀ u v, b u v = b v u) ∧
      (∀ v, b v v = 0) ∧
      (∀ u v, 0 ≤ b u v) ∧
      (∀ v, ∑ w, b v w = 2) ∧
      (∀ u v, x u v = 0 → b u v = 0) ∧
      (∀ k (w : W k), cutWeight b
        ((univ.filter fun t : W k => w ≤ t).image (Sigma.mk k : W k → Σ m, W m)) = 2) ∧
      (∀ u v, ∃ n : ℕ, 2 * b u v = n) ∧
      ((∀ u v, x u v = (a u v + b u v) / 2) ∨
       (∀ u v, x u v = (a u v + 2 * b u v) / 3)) := by
  let Good (y : (Σ k, W k) → (Σ k, W k) → ℝ) : Prop :=
    (∀ u v, y u v = y v u) ∧
    (∀ v, y v v = 0) ∧
    (∀ u v, 0 ≤ y u v) ∧
    (∀ v, ∑ w, y v w = 2) ∧
    (∀ u v, x u v = 0 → y u v = 0) ∧
    (∀ k (w : W k), cutWeight y
      ((univ.filter fun t : W k => w ≤ t).image (Sigma.mk k : W k → Σ m, W m)) = 2) ∧
    (∀ u v, ∃ n : ℕ, 2 * y u v = n)
  have hx_mass : bundleMass x i j = 1 := by
    have hcut_pair := cutWeight_armUnion_pair hx.1.symm hij
    have hxi := cutWeight_armUnion_singleton i (ht i)
    have hxj := cutWeight_armUnion_singleton j (ht j)
    linarith
  obtain ⟨a, hasym, hadiag, hann, harow, hazero, hat, hahalf, hle⟩ :=
    bundle_bracket hx.1 ht i j hij 1
  obtain ⟨b, hbsym, hbdiag, hbnn, hbrow, hbzero, hbt, hbhalf, hge⟩ :=
    bundle_bracket hx.1 ht i j hij (-1)
  have ha : Good a := ⟨hasym, hadiag, hann, harow, hazero, hat, hahalf⟩
  have hb : Good b := ⟨hbsym, hbdiag, hbnn, hbrow, hbzero, hbt, hbhalf⟩
  have hble : bundleMass b i j ≤ 2 := by
    have hbi := cutWeight_armUnion_singleton i (hbt i)
    have hsum := cutWeight_armUnion_singleton_eq_sum b i
    have hmem : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
    have hnn : ∀ k ∈ univ.erase i, 0 ≤ bundleMass b i k := fun k _ =>
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hbnn ⟨i, u⟩ ⟨k, v⟩
    have hsingle := Finset.single_le_sum hnn hmem
    linarith
  obtain ⟨ka, hka⟩ := bundleMass_half_integral hahalf i j
  obtain ⟨kb, hkb⟩ := bundleMass_half_integral hbhalf i j
  have hka_le : ka ≤ 2 := by
    have h : (ka : ℝ) ≤ 2 := by linarith
    exact_mod_cast h
  have hkb_ge : 2 ≤ kb := by
    have h : (2 : ℝ) ≤ (kb : ℝ) := by linarith
    exact_mod_cast h
  have hkb_le : kb ≤ 4 := by
    have h : (kb : ℝ) ≤ 4 := by linarith
    exact_mod_cast h
  suffices h : ∃ p q, Good p ∧ Good q ∧
      ((∀ u v, x u v = (p u v + q u v) / 2) ∨
       (∀ u v, x u v = (p u v + 2 * q u v) / 3)) by
    obtain ⟨p, q, ⟨hps, hpd, hpnn, hpr, hpz, hpt, hph⟩,
      ⟨hqs, hqd, hqnn, hqr, hqz, hqt, hqh⟩, hcomb⟩ := h
    exact ⟨p, q, hps, hpd, hpnn, hpr, hpz, hpt, hph, hqs, hqd, hqnn, hqr, hqz, hqt, hqh, hcomb⟩
  have hhalf : ∀ p q, Good p → Good q → bundleMass p i j + bundleMass q i j = 2 →
      ∃ p' q', Good p' ∧ Good q' ∧
        ((∀ u v, x u v = (p' u v + q' u v) / 2) ∨
         (∀ u v, x u v = (p' u v + 2 * q' u v) / 3)) := by
    intro p q hp hq hbm
    have hxy := bundle_interpolate hx ht hij hpair huniq
      hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
      hq.1 hq.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1
      (r := 1 / 2) (s := 1 / 2) (by norm_num) (by linarith)
    exact ⟨p, q, hp, hq, Or.inl fun u v => by linarith [hxy u v]⟩
  have hthird : ∀ p q, Good p → Good q → bundleMass p i j + 2 * bundleMass q i j = 3 →
      ∃ p' q', Good p' ∧ Good q' ∧
        ((∀ u v, x u v = (p' u v + q' u v) / 2) ∨
         (∀ u v, x u v = (p' u v + 2 * q' u v) / 3)) := by
    intro p q hp hq hbm
    have hxy := bundle_interpolate hx ht hij hpair huniq
      hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
      hq.1 hq.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1
      (r := 1 / 3) (s := 2 / 3) (by norm_num) (by linarith)
    exact ⟨p, q, hp, hq, Or.inr fun u v => by linarith [hxy u v]⟩
  have hcases :
      ka = 2 ∨ kb = 2 ∨ ka + kb = 4 ∨ (ka = 0 ∧ kb = 3) ∨ (ka = 1 ∧ kb = 4) := by omega
  rcases hcases with rfl | rfl | h4 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hhalf a a ha ha (by simp only [Nat.cast_ofNat] at hka; linarith)
  · exact hhalf b b hb hb (by simp only [Nat.cast_ofNat] at hkb; linarith)
  · exact hhalf a b ha hb (by
      have h4r : (ka : ℝ) + (kb : ℝ) = 4 := by exact_mod_cast h4
      linarith)
  · exact hthird a b ha hb (by simp only [Nat.cast_zero, Nat.cast_ofNat] at hka hkb; linarith)
  · exact hthird b a hb ha (by simp only [Nat.cast_one, Nat.cast_ofNat] at hka hkb; linarith)

/-- Show that an extreme point with one tight block pair has the same denominator `4` or `6`.
One denominator applies to the full table. -/
theorem single_pair_denominator
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : x ∈ Set.extremePoints ℝ {y | SubtourFeasible y})
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    {i j : I} (hij : i ≠ j)
    (hpair : cutWeight x (armUnion W {i, j}) = 2)
    (huniq : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      cutWeight x (armUnion W S) = 2 → S = {i, j} ∨ Sᶜ = {i, j}) :
    (∀ u v, ∃ n : ℕ, 4 * x u v = n) ∨ (∀ u v, ∃ n : ℕ, 6 * x u v = n) := by
  obtain ⟨a, b, _, _, _, _, _, _, hahalf, _, _, _, _, _, _, hbhalf, hcomb⟩ :=
    single_pair_interpolation hx ht hij hpair huniq
  rcases hcomb with h2 | h3
  · left
    intro u v
    obtain ⟨na, hna⟩ := hahalf u v
    obtain ⟨nb, hnb⟩ := hbhalf u v
    refine ⟨na + nb, ?_⟩
    push_cast
    linarith [h2 u v]
  · right
    intro u v
    obtain ⟨na, hna⟩ := hahalf u v
    obtain ⟨nb, hnb⟩ := hbhalf u v
    refine ⟨na + 2 * nb, ?_⟩
    push_cast
    linarith [h3 u v]

#print axioms single_pair_interpolation
#print axioms single_pair_denominator

end TightChain
