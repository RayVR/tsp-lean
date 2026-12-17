import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path Subtour Cut Bounds

The fixed edges have weight `w`. Free edges have weight `y` and join path endpoints.
Each nonconstant Boolean map gives a cut of weight at least two if the component cuts meet this bound.
The proof counts the changes of color along each path.
-/

namespace PathSubtour

section CutBasics

/-- A Boolean map is nonconstant when two inputs have different values. -/
def Nonconstant {α : Type*} (f : α → Bool) : Prop :=
  ∃ u v : α, f u ≠ f v

/-- A Boolean map is constant on component `i` when all vertices of `i` have
the same value. -/
def ConstOnComp {V C : Type*} (comp : V → C) (i : C) (f : V → Bool) : Prop :=
  ∀ u v : V, comp u = i → comp v = i → f u = f v

instance instDecidableConstOnComp {V C : Type*} [Fintype V] [DecidableEq C]
    (comp : V → C) (i : C) (f : V → Bool) :
    Decidable (ConstOnComp comp i f) := by
  unfold ConstOnComp
  infer_instance

/-- An endpoint is one of the vertices `a i` or `b i`. -/
def IsEndpoint {V C : Type*} (a b : C → V) (u : V) : Prop :=
  ∃ i : C, u = a i ∨ u = b i

/-- Half the sum of edge weights across the cut of `f`. -/
noncomputable def cut {V : Type*} [Fintype V] (w : V → V → ℝ) (f : V → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if f u ≠ f v then w u v else 0

/-- A constant component has charge zero. A split component has charge one for
different endpoint colors and two for identical endpoint colors. -/
def pathCharge {V C : Type*} [Fintype V] [DecidableEq C]
    (comp : V → C) (a b : C → V) (i : C) (f : V → Bool) : ℝ :=
  if ConstOnComp comp i f then 0
  else if f (a i) ≠ f (b i) then 1
  else 2

theorem pathCharge_nonneg {V C : Type*} [Fintype V] [DecidableEq C]
    (comp : V → C) (a b : C → V) (i : C) (f : V → Bool) :
    0 ≤ pathCharge comp a b i f := by
  unfold pathCharge
  split_ifs <;> norm_num

theorem one_le_pathCharge_of_not_const {V C : Type*} [Fintype V] [DecidableEq C]
    (comp : V → C) (a b : C → V) (i : C) (f : V → Bool)
    (h : ¬ ConstOnComp comp i f) :
    1 ≤ pathCharge comp a b i f := by
  unfold pathCharge
  rw [if_neg h]
  split_ifs <;> norm_num

theorem cut_nonneg {V : Type*} [Fintype V] {w : V → V → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) (f : V → Bool) :
    0 ≤ cut w f := by
  unfold cut
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact hw u v
  · exact le_rfl

theorem cut_zero {V : Type*} [Fintype V] (f : V → Bool) :
    cut (fun _ _ : V => (0 : ℝ)) f = 0 := by
  simp [cut]

theorem cut_add {V : Type*} [Fintype V] (w y : V → V → ℝ) (f : V → Bool) :
    cut (w + y) f = cut w f + cut y f := by
  unfold cut
  have hinner :
      ∀ u v : V,
        (if f u ≠ f v then (w + y) u v else 0) =
          (if f u ≠ f v then w u v else 0) + (if f u ≠ f v then y u v else 0) := by
    intro u v
    split_ifs <;> simp [Pi.add_apply]
  simp_rw [hinner, Finset.sum_add_distrib]
  ring

theorem cut_mono {V : Type*} [Fintype V] {w₁ w₂ : V → V → ℝ}
    (h : ∀ u v, w₁ u v ≤ w₂ u v) (f : V → Bool) :
    cut w₁ f ≤ cut w₂ f := by
  unfold cut
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  split_ifs
  · exact h u v
  · exact le_rfl

theorem cut_sum {V C : Type*} [Fintype V] [Fintype C]
    (W : C → V → V → ℝ) (f : V → Bool) :
    cut (fun u v => ∑ i : C, W i u v) f = ∑ i : C, cut (W i) f := by
  unfold cut
  rw [← Finset.mul_sum]
  congr 1
  have hswap :
      ∀ u v : V,
        (if f u ≠ f v then ∑ i : C, W i u v else 0) =
          ∑ i : C, if f u ≠ f v then W i u v else 0 := by
    intro u v
    split_ifs <;> simp
  simp_rw [hswap]
  calc
    ∑ u : V, ∑ v : V, ∑ i : C, (if f u ≠ f v then W i u v else 0)
        = ∑ u : V, ∑ i : C, ∑ v : V, (if f u ≠ f v then W i u v else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          exact Finset.sum_comm
    _ = ∑ i : C, ∑ u : V, ∑ v : V, (if f u ≠ f v then W i u v else 0) := by
          exact Finset.sum_comm

end CutBasics

section EndpointPerturbation

variable {V C : Type*} [Fintype V] [DecidableEq V]

/-- A change at `z` alone can increase the cut by at most the row sum at `z`. -/
theorem cut_sub_le_rowSum
    {a b : C → V} {y : V → V → ℝ}
    (hy_nonneg : ∀ u v, 0 ≤ y u v)
    (hy_symm : ∀ u v, y u v = y v u)
    (hy_supp : ∀ u v, y u v ≠ 0 → IsEndpoint a b u)
    {z : V} {f f' : V → Bool}
    (hagree : ∀ u : V, IsEndpoint a b u → u ≠ z → f u = f' u) :
    cut y f' - cut y f ≤ ∑ v : V, y z v := by
  have hpt :
      ∀ u v : V,
        (if f' u ≠ f' v then y u v else 0) - (if f u ≠ f v then y u v else 0) ≤
          (if u = z then y z v else 0) + (if v = z then y u z else 0) := by
    intro u v
    by_cases hy0 : y u v = 0
    · simp only [hy0, ite_self, sub_self]
      apply add_nonneg <;> split_ifs <;> first | exact le_rfl | exact hy_nonneg _ _
    · have hu_end : IsEndpoint a b u := hy_supp u v hy0
      have hv_end : IsEndpoint a b v := by
        apply hy_supp v u
        rwa [hy_symm v u]
      by_cases huz : u = z
      · subst huz
        have h1 : (if f' u ≠ f' v then y u v else 0) ≤ y u v := by
          split_ifs
          · exact le_rfl
          · exact hy_nonneg u v
        have h2 : (0 : ℝ) ≤ if f u ≠ f v then y u v else 0 := by
          split_ifs
          · exact hy_nonneg u v
          · exact le_rfl
        have h3 : (0 : ℝ) ≤ if v = u then y u u else 0 := by
          split_ifs
          · exact hy_nonneg u u
          · exact le_rfl
        simp only [↓reduceIte]
        linarith
      · by_cases hvz : v = z
        · subst hvz
          have h1 : (if f' u ≠ f' v then y u v else 0) ≤ y u v := by
            split_ifs
            · exact le_rfl
            · exact hy_nonneg u v
          have h2 : (0 : ℝ) ≤ if f u ≠ f v then y u v else 0 := by
            split_ifs
            · exact hy_nonneg u v
            · exact le_rfl
          simp only [huz, ↓reduceIte, zero_add]
          linarith
        · have hfu : f u = f' u := hagree u hu_end huz
          have hfv : f v = f' v := hagree v hv_end hvz
          simp only [hfu, hfv, sub_self, huz, hvz, ↓reduceIte, add_zero, le_rfl]
  have hsum :
      ∑ u : V, ∑ v : V,
          ((if f' u ≠ f' v then y u v else 0) - (if f u ≠ f v then y u v else 0)) ≤
        ∑ u : V, ∑ v : V,
          ((if u = z then y z v else 0) + (if v = z then y u z else 0)) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
  have hrhs1 :
      ∑ u : V, ∑ v : V, (if u = z then y z v else 0) = ∑ v : V, y z v := by
    have hinner :
        ∀ u : V, (∑ v : V, if u = z then y z v else 0) = if u = z then ∑ v : V, y z v else 0 := by
      intro u
      split_ifs <;> simp
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ z (fun _ => ∑ v : V, y z v)]
    simp
  have hrhs2 :
      ∑ u : V, ∑ v : V, (if v = z then y u z else 0) = ∑ v : V, y z v := by
    have hinner : ∀ u : V, (∑ v : V, if v = z then y u z else 0) = y u z := by
      intro u
      rw [Finset.sum_ite_eq' Finset.univ z (fun _ => y u z)]
      simp
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun u _ => hy_symm u z
  have hrhs :
      ∑ u : V, ∑ v : V,
          ((if u = z then y z v else 0) + (if v = z then y u z else 0)) =
        2 * ∑ v : V, y z v := by
    simp_rw [Finset.sum_add_distrib]
    rw [hrhs1, hrhs2]
    ring
  have hlhs :
      cut y f' - cut y f =
        (1 / 2 : ℝ) *
          ∑ u : V, ∑ v : V,
            ((if f' u ≠ f' v then y u v else 0) - (if f u ≠ f v then y u v else 0)) := by
    unfold cut
    simp_rw [Finset.sum_sub_distrib]
    ring
  rw [hlhs]
  rw [hrhs] at hsum
  linarith

/-- A color change at one endpoint changes `cut y` by at most the row sum at
that endpoint. -/
theorem abs_cut_sub_le_rowSum
    {a b : C → V} {y : V → V → ℝ}
    (hy_nonneg : ∀ u v, 0 ≤ y u v)
    (hy_symm : ∀ u v, y u v = y v u)
    (hy_supp : ∀ u v, y u v ≠ 0 → IsEndpoint a b u)
    {z : V} {f f' : V → Bool}
    (hagree : ∀ u : V, IsEndpoint a b u → u ≠ z → f u = f' u) :
    |cut y f' - cut y f| ≤ ∑ v : V, y z v := by
  rw [abs_sub_le_iff]
  refine ⟨cut_sub_le_rowSum hy_nonneg hy_symm hy_supp hagree, ?_⟩
  exact cut_sub_le_rowSum hy_nonneg hy_symm hy_supp (fun u hu huz => (hagree u hu huz).symm)

end EndpointPerturbation

section AbstractCutLemma

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- Subtour bound for two or more components with endpoint row sums at most one. -/
theorem two_le_cut_add_of_two_le_card
    {comp : V → C} {a b : C → V}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    {w y : V → V → ℝ}
    (hy_nonneg : ∀ u v, 0 ≤ y u v)
    (hy_symm : ∀ u v, y u v = y v u)
    (hy_supp : ∀ u v, y u v ≠ 0 → IsEndpoint a b u)
    (hy_row : ∀ u : V, IsEndpoint a b u → ∑ v : V, y u v ≤ 1)
    (hy_comp : ∀ g : C → Bool, Nonconstant g → 2 ≤ cut y (g ∘ comp))
    (hcard : 2 ≤ Fintype.card C)
    {f : V → Bool}
    (hw_cut : ∑ i : C, pathCharge comp a b i f ≤ cut w f)
    (hf : Nonconstant f) :
    2 ≤ cut (w + y) f := by
  rw [cut_add]
  have hy0 : 0 ≤ cut y f := cut_nonneg hy_nonneg f
  have hw0 : 0 ≤ cut w f :=
    le_trans (Finset.sum_nonneg fun i _ => pathCharge_nonneg comp a b i f) hw_cut
  by_cases hw2 : 2 ≤ cut w f
  · linarith
  · push_neg at hw2
    let S : Finset C := Finset.univ.filter (fun i : C => ¬ ConstOnComp comp i f)
    have hS_le : (S.card : ℝ) ≤ cut w f := by
      calc
        (S.card : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ S, pathCharge comp a b i f := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact one_le_pathCharge_of_not_const comp a b i f (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : C, pathCharge comp a b i f := by
            refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
            exact pathCharge_nonneg comp a b i f
        _ ≤ cut w f := hw_cut
    have hS_lt : S.card < 2 := by
      have hreal : (S.card : ℝ) < (2 : ℕ) := by
        simpa using lt_of_le_of_lt hS_le hw2
      exact Nat.cast_lt.mp hreal
    rcases Nat.eq_zero_or_pos S.card with hS0 | hS_pos
    · have hall : ∀ i : C, ConstOnComp comp i f := by
        intro i
        by_contra hni
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hiS⟩
        omega
      let g : C → Bool := fun i => f (a i)
      have hfg : f = g ∘ comp := by
        funext u
        exact hall (comp u) u (a (comp u)) rfl (hcomp_a (comp u))
      have hg : Nonconstant g := by
        rcases hf with ⟨u, v, huv⟩
        refine ⟨comp u, comp v, ?_⟩
        simpa [hfg] using huv
      have hy2 : 2 ≤ cut y f := by
        rw [hfg]
        exact hy_comp g hg
      linarith
    · have hS1 : S.card = 1 := by omega
      rcases Finset.card_eq_one.mp hS1 with ⟨i₀, hS_eq⟩
      have hi₀_mem : i₀ ∈ S := by
        rw [hS_eq]
        exact Finset.mem_singleton_self i₀
      have hi₀_nc : ¬ ConstOnComp comp i₀ f := (Finset.mem_filter.mp hi₀_mem).2
      have hother_const : ∀ k : C, k ≠ i₀ → ConstOnComp comp k f := by
        intro k hk
        by_contra hnk
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnk⟩
        rw [hS_eq, Finset.mem_singleton] at hkS
        exact hk hkS
      have hcharge_le : pathCharge comp a b i₀ f ≤ cut w f :=
        le_trans
          (Finset.single_le_sum (fun i _ => pathCharge_nonneg comp a b i f) (Finset.mem_univ i₀))
          hw_cut
      have hw1 : 1 ≤ cut w f :=
        le_trans (one_le_pathCharge_of_not_const comp a b i₀ f hi₀_nc) hcharge_le
      have hab_ne : f (a i₀) ≠ f (b i₀) := by
        intro hab_eq
        have hc2 : pathCharge comp a b i₀ f = 2 := by
          unfold pathCharge
          rw [if_neg hi₀_nc, if_neg (not_not.mpr hab_eq)]
        linarith
      have herase_pos : 0 < (Finset.univ.erase i₀).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
        omega
      rcases Finset.card_pos.mp herase_pos with ⟨j, hj_mem⟩
      have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj_mem).1
      let col : Bool := !(f (a j))
      let g : C → Bool := fun k => if k = i₀ then col else f (a k)
      have hg : Nonconstant g := by
        refine ⟨i₀, j, ?_⟩
        simp only [g, ↓reduceIte, hj_ne, col]
        cases f (a j) <;> decide
      let z : V := if f (a i₀) = col then b i₀ else a i₀
      have hz_end : IsEndpoint a b z := by
        dsimp only [z]
        split_ifs
        · exact ⟨i₀, Or.inr rfl⟩
        · exact ⟨i₀, Or.inl rfl⟩
      have hagree : ∀ u : V, IsEndpoint a b u → u ≠ z → f u = (g ∘ comp) u := by
        intro u hu huz
        rcases hu with ⟨k, rfl | rfl⟩
        · by_cases hk : k = i₀
          · subst hk
            simp only [Function.comp_apply, hcomp_a, g, ↓reduceIte]
            dsimp only [z] at huz
            split_ifs at huz with hcol
            · exact hcol
            · exact False.elim (huz rfl)
          · simp only [Function.comp_apply, hcomp_a, g, hk, ↓reduceIte]
        · by_cases hk : k = i₀
          · subst hk
            simp only [Function.comp_apply, hcomp_b, g, ↓reduceIte]
            dsimp only [z] at huz
            split_ifs at huz with hcol
            · exact False.elim (huz rfl)
            · cases ha : f (a k) <;> cases hb : f (b k) <;> cases hc : col <;> simp_all
          · simp only [Function.comp_apply, hcomp_b, g, hk, ↓reduceIte]
            exact hother_const k hk (b k) (a k) (hcomp_b k) (hcomp_a k)
      have hdiff : cut y (g ∘ comp) - cut y f ≤ ∑ v : V, y z v :=
        cut_sub_le_rowSum hy_nonneg hy_symm hy_supp hagree
      have hrow : ∑ v : V, y z v ≤ 1 := hy_row z hz_end
      have hgy : 2 ≤ cut y (g ∘ comp) := hy_comp g hg
      linarith

/-- Subtour bound for three or more components with unit endpoint row sums. -/
theorem two_le_cut_add
    {comp : V → C} {a b : C → V}
    (hcomp_a : ∀ i : C, comp (a i) = i)
    (hcomp_b : ∀ i : C, comp (b i) = i)
    {w y : V → V → ℝ}
    (hy_nonneg : ∀ u v, 0 ≤ y u v)
    (hy_symm : ∀ u v, y u v = y v u)
    (hy_supp : ∀ u v, y u v ≠ 0 → IsEndpoint a b u)
    (hy_row_a : ∀ i : C, ∑ v : V, y (a i) v = 1)
    (hy_row_b : ∀ i : C, ∑ v : V, y (b i) v = 1)
    (hw_cut : ∀ f : V → Bool, ∑ i : C, pathCharge comp a b i f ≤ cut w f)
    (hy_comp : ∀ g : C → Bool, Nonconstant g → 2 ≤ cut y (g ∘ comp))
    (hcard : 3 ≤ Fintype.card C) :
    ∀ f : V → Bool, Nonconstant f → 2 ≤ cut (w + y) f := by
  intro f hf
  refine two_le_cut_add_of_two_le_card hcomp_a hcomp_b hy_nonneg hy_symm hy_supp ?_ hy_comp
    (by omega) (hw_cut f) hf
  rintro u ⟨i, rfl | rfl⟩
  · exact (hy_row_a i).le
  · exact (hy_row_b i).le

end AbstractCutLemma

section ListPathCharge

/-- Number of color changes between adjacent vertices of a list. -/
def listCut {V : Type*} (f : V → Bool) : List V → ℕ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => (if f u ≠ f v then 1 else 0) + listCut f (v :: rest)

/-- Indicator matrix of the undirected edge `{u, v}`. -/
def edgeWeight {V : Type*} [DecidableEq V] (u v x y : V) : ℝ :=
  if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0

/-- Sum of edge indicators for adjacent pairs of a list. -/
def listWeight {V : Type*} [DecidableEq V] : List V → V → V → ℝ
  | [] => fun _ _ => 0
  | [_] => fun _ _ => 0
  | u :: v :: rest => fun x y => edgeWeight u v x y + listWeight (v :: rest) x y

theorem one_le_listCut_of_head_ne_last {V : Type*} (f : V → Bool) :
    ∀ (L : List V) (hL : L ≠ []), f (L.head hL) ≠ f (L.getLast hL) → 1 ≤ listCut f L
  | [], hL, _ => (hL rfl).elim
  | [_], _, hne => (hne rfl).elim
  | u :: v :: rest, _, hne => by
      dsimp only [listCut]
      by_cases huv : f u ≠ f v
      · simp [huv]
      · push_neg at huv
        have htail : f ((v :: rest).head (List.cons_ne_nil v rest)) ≠
            f ((v :: rest).getLast (List.cons_ne_nil v rest)) := by
          simpa [huv] using hne
        have ih := one_le_listCut_of_head_ne_last f (v :: rest) (List.cons_ne_nil v rest) htail
        omega

theorem two_le_listCut_of_mem_ne_head {V : Type*} (f : V → Bool) :
    ∀ (L : List V) (hL : L ≠ []),
      f (L.head hL) = f (L.getLast hL) →
      (∃ z ∈ L, f z ≠ f (L.head hL)) →
      2 ≤ listCut f L
  | [], hL, _, _ => (hL rfl).elim
  | [x], _, _, ⟨z, hz, hne⟩ => by
      simp only [List.mem_singleton] at hz
      subst hz
      exact (hne rfl).elim
  | u :: v :: rest, _, heq, ⟨z, hz, hne⟩ => by
      dsimp only [listCut]
      by_cases huv : f u ≠ f v
      · have htail : f ((v :: rest).head (List.cons_ne_nil v rest)) ≠
            f ((v :: rest).getLast (List.cons_ne_nil v rest)) := by
          have heq' : f u = f ((v :: rest).getLast (List.cons_ne_nil v rest)) := by
            simpa using heq
          simpa [heq'] using huv.symm
        have h1 := one_le_listCut_of_head_ne_last f (v :: rest) (List.cons_ne_nil v rest) htail
        simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte]
        omega
      · push_neg at huv
        have hz_tail : z ∈ v :: rest := by
          rcases List.mem_cons.mp hz with rfl | hmem
          · exact (hne rfl).elim
          · exact hmem
        have heq_tail : f ((v :: rest).head (List.cons_ne_nil v rest)) =
            f ((v :: rest).getLast (List.cons_ne_nil v rest)) := by
          simpa [huv] using heq
        have hne_tail : ∃ w ∈ v :: rest,
            f w ≠ f ((v :: rest).head (List.cons_ne_nil v rest)) := by
          refine ⟨z, hz_tail, ?_⟩
          simpa [huv] using hne
        have ih :=
          two_le_listCut_of_mem_ne_head f (v :: rest) (List.cons_ne_nil v rest) heq_tail hne_tail
        omega

theorem pathCharge_le_listCut {V C : Type*} [Fintype V] [DecidableEq C]
    {comp : V → C} {a b : C → V} {i : C}
    {L : List V} (hL : L ≠ [])
    (hhead : L.head hL = a i)
    (hlast : L.getLast hL = b i)
    (hmem : ∀ u : V, comp u = i → u ∈ L)
    (f : V → Bool) :
    pathCharge comp a b i f ≤ (listCut f L : ℝ) := by
  unfold pathCharge
  split_ifs with hconst hab
  · exact Nat.cast_nonneg _
  · have hne : f (L.head hL) ≠ f (L.getLast hL) := by
      rwa [hhead, hlast]
    have h1 : 1 ≤ listCut f L := one_le_listCut_of_head_ne_last f L hL hne
    exact_mod_cast h1
  · push_neg at hab
    have hneq_ex : ∃ z ∈ L, f z ≠ f (L.head hL) := by
      have hnc : ∃ u v : V, comp u = i ∧ comp v = i ∧ f u ≠ f v := by
        simpa [ConstOnComp] using hconst
      rcases hnc with ⟨u, v, hu, hv, huv⟩
      by_cases hfa : f u ≠ f (a i)
      · exact ⟨u, hmem u hu, by rwa [hhead]⟩
      · push_neg at hfa
        refine ⟨v, hmem v hv, ?_⟩
        rw [hhead, ← hfa]
        exact huv.symm
    have heq : f (L.head hL) = f (L.getLast hL) := by
      rw [hhead, hlast, hab]
    have h2 : 2 ≤ listCut f L := two_le_listCut_of_mem_ne_head f L hL heq hneq_ex
    exact_mod_cast h2

theorem cut_edgeWeight {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (f : V → Bool) :
    cut (edgeWeight u v) f = if f u ≠ f v then 1 else 0 := by
  unfold cut edgeWeight
  by_cases hf : f u ≠ f v
  · have huv : u ≠ v := by
      intro h
      subst h
      exact hf rfl
    have hinner :
        ∀ x : V,
          (∑ y : V,
              if f x ≠ f y then if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then (1 : ℝ) else 0
              else 0) =
            (if x = u then (1 : ℝ) else 0) + (if x = v then (1 : ℝ) else 0) := by
      intro x
      by_cases hxu : x = u
      · subst hxu
        rw [Finset.sum_eq_single v]
        · simp [hf, huv]
        · intro y _ hyv
          simp [hyv, huv]
        · intro hv
          exact (hv (Finset.mem_univ v)).elim
      · by_cases hxv : x = v
        · subst hxv
          rw [Finset.sum_eq_single u]
          · simp [hf.symm, Ne.symm huv]
          · intro y _ hyu
            simp [hyu, Ne.symm huv]
          · intro hu
            exact (hu (Finset.mem_univ u)).elim
        · rw [Finset.sum_eq_zero]
          · simp [hxu, hxv]
          · intro y _
            simp [hxu, hxv]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' Finset.univ u (fun _ => (1 : ℝ))]
    rw [Finset.sum_ite_eq' Finset.univ v (fun _ => (1 : ℝ))]
    simp [hf]
    norm_num
  · push_neg at hf
    have hzero :
        ∀ x y : V,
          (if f x ≠ f y then if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then (1 : ℝ) else 0 else 0) =
            0 := by
      intro x y
      split_ifs with hxy hmatch
      · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hxy hf).elim
        · exact (hxy hf.symm).elim
      · rfl
      · rfl
    simp_rw [hzero]
    simp [hf]

theorem cut_listWeight {V : Type*} [Fintype V] [DecidableEq V] (f : V → Bool) :
    ∀ L : List V, cut (listWeight L) f = (listCut f L : ℝ)
  | [] => by simp [listWeight, listCut, cut_zero]
  | [_] => by simp [listWeight, listCut, cut_zero]
  | u :: v :: rest => by
      have hadd : listWeight (u :: v :: rest) = edgeWeight u v + listWeight (v :: rest) := rfl
      rw [hadd, cut_add, cut_edgeWeight, cut_listWeight f (v :: rest)]
      simp only [listCut, Nat.cast_add]
      split_ifs <;> norm_num

theorem listWeight_nonneg {V : Type*} [DecidableEq V] :
    ∀ (L : List V) (x y : V), 0 ≤ listWeight L x y
  | [], _, _ => le_rfl
  | [_], _, _ => le_rfl
  | u :: v :: rest, x, y => by
      dsimp only [listWeight, edgeWeight]
      have h1 : (0 : ℝ) ≤ if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0 := by
        split_ifs <;> norm_num
      exact add_nonneg h1 (listWeight_nonneg (v :: rest) x y)

theorem listWeight_symm {V : Type*} [DecidableEq V] :
    ∀ (L : List V) (x y : V), listWeight L x y = listWeight L y x
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | u :: v :: rest, x, y => by
      dsimp only [listWeight, edgeWeight]
      have h1 :
          (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then (1 : ℝ) else 0) =
            if (y = u ∧ x = v) ∨ (y = v ∧ x = u) then (1 : ℝ) else 0 := by
        congr 1
        exact propext ⟨fun h => by tauto, fun h => by tauto⟩
      rw [h1, listWeight_symm (v :: rest) x y]

theorem listWeight_diag {V : Type*} [DecidableEq V] :
    ∀ (L : List V), L.Nodup → ∀ x : V, listWeight L x x = 0
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | u :: v :: rest, hnd, x => by
      rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd_tail⟩
      have huv : u ≠ v := fun h => hu_not (h ▸ List.mem_cons_self)
      have hedge : edgeWeight u v x x = 0 := by
        dsimp only [edgeWeight]
        rw [if_neg]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact huv rfl
        · exact huv rfl
      dsimp only [listWeight]
      rw [hedge, listWeight_diag (v :: rest) hnd_tail x, zero_add]

theorem listWeight_eq_zero_of_not_mem {V : Type*} [DecidableEq V] :
    ∀ (L : List V) {x y : V}, (x ∉ L ∨ y ∉ L) → listWeight L x y = 0
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | u :: v :: rest, x, y, hnot => by
      have hedge : edgeWeight u v x y = 0 := by
        dsimp only [edgeWeight]
        rw [if_neg]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rcases hnot with hx | hy
          · exact hx List.mem_cons_self
          · exact hy (List.mem_cons_of_mem x List.mem_cons_self)
        · rcases hnot with hx | hy
          · exact hx (List.mem_cons_of_mem y List.mem_cons_self)
          · exact hy List.mem_cons_self
      have hnot_tail : x ∉ v :: rest ∨ y ∉ v :: rest := by
        rcases hnot with hx | hy
        · exact Or.inl (fun h => hx (List.mem_cons_of_mem u h))
        · exact Or.inr (fun h => hy (List.mem_cons_of_mem u h))
      dsimp only [listWeight]
      rw [hedge, listWeight_eq_zero_of_not_mem (v :: rest) hnot_tail, zero_add]

theorem listWeight_le_of_chain' {V : Type*} [DecidableEq V] {w : V → V → ℝ}
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) :
    ∀ (L : List V), L.Nodup → List.Chain' (fun u v => 1 ≤ w u v) L →
      ∀ x y : V, listWeight L x y ≤ w x y
  | [], _, _, x, y => hw_nonneg x y
  | [_], _, _, x, y => hw_nonneg x y
  | u :: v :: rest, hnd, hch, x, y => by
      rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd_tail⟩
      rcases List.chain'_cons.mp hch with ⟨huv, hch_tail⟩
      dsimp only [listWeight]
      by_cases hmatch : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
      · have hzero : listWeight (v :: rest) x y = 0 := by
          apply listWeight_eq_zero_of_not_mem
          rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl hu_not
          · exact Or.inr hu_not
        rw [hzero, add_zero]
        dsimp only [edgeWeight]
        rw [if_pos hmatch]
        rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · rwa [hw_symm]
      · have hedge : edgeWeight u v x y = 0 := by
          dsimp only [edgeWeight]
          rw [if_neg hmatch]
        rw [hedge, zero_add]
        exact listWeight_le_of_chain' hw_nonneg hw_symm (v :: rest) hnd_tail hch_tail x y

/-- Nonempty simple paths that cover all components give the `pathCharge` bound
on `cut w`. -/
theorem sum_pathCharge_le_cut_of_paths
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {comp : V → C} {a b : C → V}
    {P : C → List V} {w : V → V → ℝ}
    (hw_nonneg : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u)
    (hP_ne : ∀ i : C, P i ≠ [])
    (hP_nd : ∀ i : C, (P i).Nodup)
    (hP_head : ∀ i : C, (P i).head (hP_ne i) = a i)
    (hP_last : ∀ i : C, (P i).getLast (hP_ne i) = b i)
    (hP_mem : ∀ i : C, ∀ u : V, u ∈ P i ↔ comp u = i)
    (hP_edges : ∀ i : C, List.Chain' (fun u v => 1 ≤ w u v) (P i))
    (f : V → Bool) :
    ∑ i : C, pathCharge comp a b i f ≤ cut w f := by
  have hle_w : ∀ x y : V, (∑ i : C, listWeight (P i) x y) ≤ w x y := by
    intro x y
    rw [Finset.sum_eq_single (comp x)]
    · exact listWeight_le_of_chain' hw_nonneg hw_symm (P (comp x))
        (hP_nd (comp x)) (hP_edges (comp x)) x y
    · intro i _ hi
      apply listWeight_eq_zero_of_not_mem
      left
      intro hx
      exact hi ((hP_mem i x).mp hx).symm
    · intro h
      exact (h (Finset.mem_univ (comp x))).elim
  calc
    ∑ i : C, pathCharge comp a b i f
        ≤ ∑ i : C, (listCut f (P i) : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact pathCharge_le_listCut (hP_ne i) (hP_head i) (hP_last i)
            (fun u hu => (hP_mem i u).mpr hu) f
    _ = ∑ i : C, cut (listWeight (P i)) f := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (cut_listWeight f (P i)).symm
    _ = cut (fun x y => ∑ i : C, listWeight (P i) x y) f := by
          exact (cut_sum (fun i => listWeight (P i)) f).symm
    _ ≤ cut w f := cut_mono hle_w f

/-- Subtour bound from nonempty simple paths `P` and endpoint-supported free
weights `y`. -/
theorem two_le_cut_add_of_paths
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {comp : V → C} {a b : C → V}
    {P : C → List V} {w y : V → V → ℝ}
    (hw_nonneg : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u)
    (hP_ne : ∀ i : C, P i ≠ [])
    (hP_nd : ∀ i : C, (P i).Nodup)
    (hP_head : ∀ i : C, (P i).head (hP_ne i) = a i)
    (hP_last : ∀ i : C, (P i).getLast (hP_ne i) = b i)
    (hP_mem : ∀ i : C, ∀ u : V, u ∈ P i ↔ comp u = i)
    (hP_edges : ∀ i : C, List.Chain' (fun u v => 1 ≤ w u v) (P i))
    (hy_nonneg : ∀ u v, 0 ≤ y u v)
    (hy_symm : ∀ u v, y u v = y v u)
    (hy_supp : ∀ u v, y u v ≠ 0 → IsEndpoint a b u)
    (hy_row_a : ∀ i : C, ∑ v : V, y (a i) v = 1)
    (hy_row_b : ∀ i : C, ∑ v : V, y (b i) v = 1)
    (hy_comp : ∀ g : C → Bool, Nonconstant g → 2 ≤ cut y (g ∘ comp))
    (hcard : 3 ≤ Fintype.card C) :
    ∀ f : V → Bool, Nonconstant f → 2 ≤ cut (w + y) f := by
  have hcomp_a : ∀ i : C, comp (a i) = i := by
    intro i
    rw [← hP_head i]
    exact (hP_mem i _).mp (List.head_mem (hP_ne i))
  have hcomp_b : ∀ i : C, comp (b i) = i := by
    intro i
    rw [← hP_last i]
    exact (hP_mem i _).mp (List.getLast_mem (hP_ne i))
  exact two_le_cut_add hcomp_a hcomp_b hy_nonneg hy_symm hy_supp hy_row_a hy_row_b
    (sum_pathCharge_le_cut_of_paths hw_nonneg hw_symm hP_ne hP_nd hP_head hP_last hP_mem hP_edges)
    hy_comp hcard

end ListPathCharge

#print axioms two_le_cut_add_of_two_le_card
#print axioms two_le_cut_add
#print axioms sum_pathCharge_le_cut_of_paths
#print axioms two_le_cut_add_of_paths

end PathSubtour
