import FractionalCuts
import Mathlib.Analysis.Convex.Birkhoff

/-!
# Prefix assignment for tight chains

A subtour point where each proper lower prefix cut is tight gives a doubly stochastic matrix.
The Birkhoff theorem gives this matrix as a convex combination of permutations.
Each positive permutation increases along the chain order from `src` to `dst`.
-/

namespace TightChain

open Finset Matrix
open scoped BigOperators

section Definitions

/-- Source endpoint of a slot in the chain assignment. -/
def src {V : Type} [DecidableEq V] [Bot V] [Top V] (i : V) : V :=
  if i = ⊤ then ⊥ else i

/-- Target endpoint of a slot in the chain assignment. -/
def dst {V : Type} [DecidableEq V] [Bot V] [Top V] (j : V) : V :=
  if j = ⊥ then ⊤ else j

end Definitions

section ChainMatrix

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] [OrderBot V] [OrderTop V]
  [Nontrivial V]

private lemma bot_ne_top' {V : Type} [LinearOrder V] [OrderBot V] [OrderTop V] [Nontrivial V] :
    (⊥ : V) ≠ ⊤ := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have ha : a = ⊥ := le_antisymm (h ▸ le_top) bot_le
  have hb : b = ⊥ := le_antisymm (h ▸ le_top) bot_le
  exact hab (ha.trans hb.symm)

omit [Fintype V] in
lemma src_bot : src (⊥ : V) = ⊥ := by
  simp [src, bot_ne_top']

omit [Fintype V] [LinearOrder V] [OrderBot V] [OrderTop V] [Nontrivial V] in
lemma src_top [Bot V] [Top V] : src (⊤ : V) = ⊥ := by
  simp [src]

omit [Fintype V] [LinearOrder V] [OrderBot V] [OrderTop V] [Nontrivial V] in
lemma src_of_ne_top [Bot V] [Top V] {i : V} (hi : i ≠ ⊤) : src i = i := by
  simp [src, hi]

omit [Fintype V] in
lemma src_ne_top (i : V) : src i ≠ ⊤ := by
  by_cases hi : i = ⊤
  · simp [src, hi, bot_ne_top']
  · simp [src, hi]

omit [Fintype V] [LinearOrder V] [OrderBot V] [OrderTop V] [Nontrivial V] in
lemma dst_bot [Bot V] [Top V] : dst (⊥ : V) = ⊤ := by
  simp [dst]

omit [Fintype V] in
lemma dst_top : dst (⊤ : V) = ⊤ := by
  simp [dst, bot_ne_top'.symm]

omit [Fintype V] [LinearOrder V] [OrderBot V] [OrderTop V] [Nontrivial V] in
lemma dst_of_ne_bot [Bot V] [Top V] {j : V} (hj : j ≠ ⊥) : dst j = j := by
  simp [dst, hj]

omit [Fintype V] in
lemma dst_ne_bot (j : V) : dst j ≠ ⊥ := by
  by_cases hj : j = ⊥
  · simp [dst, hj, bot_ne_top'.symm]
  · simp [dst, hj]

private lemma sum_split_bot_top (f : V → ℝ) :
    ∑ i : V, f i = f ⊥ + f ⊤ + ∑ i ∈ (Finset.univ.erase ⊥).erase ⊤, f i := by
  have h1 : f ⊥ + ∑ i ∈ Finset.univ.erase ⊥, f i = ∑ i : V, f i :=
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⊥)
  have htop_mem : (⊤ : V) ∈ Finset.univ.erase ⊥ :=
    Finset.mem_erase.mpr ⟨bot_ne_top'.symm, Finset.mem_univ ⊤⟩
  have h2 : f ⊤ + ∑ i ∈ (Finset.univ.erase ⊥).erase ⊤, f i =
      ∑ i ∈ Finset.univ.erase ⊥, f i :=
    Finset.add_sum_erase (Finset.univ.erase ⊥) f htop_mem
  linarith

private lemma sum_src_div {g : V → ℝ} (hg : g ⊤ = 0) :
    (∑ i : V, g (src i) / (if src i = ⊥ then (2 : ℝ) else 1)) = ∑ u : V, g u := by
  rw [sum_split_bot_top (fun i => g (src i) / (if src i = ⊥ then (2 : ℝ) else 1)),
    sum_split_bot_top g]
  have hrest :
      ∑ i ∈ (Finset.univ.erase ⊥).erase ⊤,
          g (src i) / (if src i = ⊥ then (2 : ℝ) else 1) =
        ∑ u ∈ (Finset.univ.erase ⊥).erase ⊤, g u := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have htop : i ≠ ⊤ := (Finset.mem_erase.mp hi).1
    have hbot : i ≠ ⊥ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [src_of_ne_top htop, hbot]
  rw [hrest, src_bot, src_top, hg]
  norm_num

private lemma sum_dst_div {f : V → ℝ} (hf : f ⊥ = 0) :
    (∑ j : V, f (dst j) / (if dst j = ⊤ then (2 : ℝ) else 1)) = ∑ v : V, f v := by
  rw [sum_split_bot_top (fun j => f (dst j) / (if dst j = ⊤ then (2 : ℝ) else 1)),
    sum_split_bot_top f]
  have hrest :
      ∑ j ∈ (Finset.univ.erase ⊥).erase ⊤,
          f (dst j) / (if dst j = ⊤ then (2 : ℝ) else 1) =
        ∑ v ∈ (Finset.univ.erase ⊥).erase ⊤, f v := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have htop : j ≠ ⊤ := (Finset.mem_erase.mp hj).1
    have hbot : j ≠ ⊥ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [dst_of_ne_bot hbot, htop]
  rw [hrest, dst_bot, dst_top, hf]
  norm_num

omit [OrderBot V] [OrderTop V] [Nontrivial V] in
private lemma compl_filter_le (i : V) :
    (Finset.univ.filter fun j => j ≤ i)ᶜ = Finset.univ.filter fun j => i < j := by
  ext j
  simp [not_le]

omit [OrderBot V] [OrderTop V] [Nontrivial V] in
private lemma compl_filter_lt (i : V) :
    (Finset.univ.filter fun j => j < i)ᶜ = insert i (Finset.univ.filter fun j => i < j) := by
  ext j
  simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    not_lt]
  exact le_iff_eq_or_lt.trans (by tauto)

omit [OrderBot V] [OrderTop V] [Nontrivial V] in
private lemma filter_le_eq_insert_lt (i : V) :
    (Finset.univ.filter fun j => j ≤ i) = insert i (Finset.univ.filter fun j => j < i) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact le_iff_eq_or_lt

omit [Nontrivial V] in
private lemma cutWeight_lt_eq_two {x : V → V → ℝ}
    (ht : ∀ i : V, i ≠ ⊤ →
      FractionalCuts.cutWeight x (Finset.univ.filter fun j => j ≤ i) = 2)
    {i : V} (hi : i ≠ ⊥) :
    FractionalCuts.cutWeight x (Finset.univ.filter fun j => j < i) = 2 := by
  have hne : (Finset.univ.filter fun j => j < i).Nonempty :=
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ ⊥, bot_lt_iff_ne_bot.mpr hi⟩⟩
  let p : V := (Finset.univ.filter fun j => j < i).max' hne
  have hp_lt : p < i := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hp_ne_top : p ≠ ⊤ := ne_top_of_lt hp_lt
  have hset : (Finset.univ.filter fun j => j < i) = Finset.univ.filter fun j => j ≤ p := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hj => Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩),
      fun hj => lt_of_le_of_lt hj hp_lt⟩
  rw [hset]
  exact ht p hp_ne_top

omit [OrderBot V] [OrderTop V] [Nontrivial V] in
private lemma sum_gt_sub_sum_lt {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x) (i : V) :
    (∑ j ∈ Finset.univ.filter (fun j => i < j), x i j) -
      (∑ j ∈ Finset.univ.filter (fun j => j < i), x i j) =
      FractionalCuts.cutWeight x (Finset.univ.filter fun j => j ≤ i) -
        FractionalCuts.cutWeight x (Finset.univ.filter fun j => j < i) := by
  have hnot_lt : i ∉ Finset.univ.filter (fun j => j < i) := by simp
  have hnot_gt : i ∉ Finset.univ.filter (fun j => i < j) := by simp
  have hle :
      FractionalCuts.cutWeight x (Finset.univ.filter fun j => j ≤ i) =
        (∑ j ∈ Finset.univ.filter (fun j => i < j), x i j) +
          ∑ u ∈ Finset.univ.filter (fun j => j < i),
            ∑ v ∈ Finset.univ.filter (fun j => i < j), x u v := by
    unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
    rw [compl_filter_le, filter_le_eq_insert_lt, Finset.sum_insert hnot_lt]
  have hlt :
      FractionalCuts.cutWeight x (Finset.univ.filter fun j => j < i) =
        (∑ j ∈ Finset.univ.filter (fun j => j < i), x i j) +
          ∑ u ∈ Finset.univ.filter (fun j => j < i),
            ∑ v ∈ Finset.univ.filter (fun j => i < j), x u v := by
    unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
    rw [compl_filter_lt]
    have hinner :
        ∀ u ∈ Finset.univ.filter (fun j => j < i),
          (∑ v ∈ insert i (Finset.univ.filter fun j => i < j), x u v) =
            x i u + ∑ v ∈ Finset.univ.filter (fun j => i < j), x u v := by
      intro u _
      rw [Finset.sum_insert hnot_gt, hx.symm u i]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  linarith

omit [OrderBot V] [OrderTop V] [Nontrivial V] in
private lemma sum_gt_add_sum_lt {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x) (i : V) :
    (∑ j ∈ Finset.univ.filter (fun j => i < j), x i j) +
      (∑ j ∈ Finset.univ.filter (fun j => j < i), x i j) = 2 := by
  have hdisj : Disjoint (Finset.univ.filter fun j => i < j)
      (Finset.univ.filter fun j => j < i) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact lt_asymm h1 h2
  have hunion :
      (Finset.univ.filter fun j => i < j) ∪ (Finset.univ.filter fun j => j < i) =
        Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    exact ⟨fun h => by rcases h with h | h; exact ne_of_gt h; exact ne_of_lt h,
      fun h => (lt_or_gt_of_ne h).symm⟩
  rw [← Finset.sum_union hdisj, hunion]
  have hrow := hx.row_sum i
  rw [← Finset.add_sum_erase Finset.univ (fun j => x i j) (Finset.mem_univ i),
    hx.diag_zero i, zero_add] at hrow
  exact hrow

/-- Sum of edge weights to greater vertices in the order. -/
theorem sum_gt_eq {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i : V, i ≠ ⊤ →
      FractionalCuts.cutWeight x (Finset.univ.filter fun j => j ≤ i) = 2)
    (i : V) :
    (∑ j ∈ Finset.univ.filter (fun j => i < j), x i j) =
      if i = ⊤ then 0 else if i = ⊥ then 2 else 1 := by
  have hadd := sum_gt_add_sum_lt hx i
  have hsub := sum_gt_sub_sum_lt hx i
  by_cases htop : i = ⊤
  · subst htop
    have hempty : (Finset.univ.filter fun j : V => ⊤ < j) = ∅ := by
      ext j
      simp
    simp [hempty]
  · by_cases hbot : i = ⊥
    · subst hbot
      have hempty : (Finset.univ.filter fun j : V => j < ⊥) = ∅ := by
        ext j
        simp
      rw [hempty, Finset.sum_empty, add_zero] at hadd
      simp [bot_ne_top', hadd]
    · have hcut_le : FractionalCuts.cutWeight x (Finset.univ.filter fun j => j ≤ i) = 2 :=
        ht i htop
      have hcut_lt : FractionalCuts.cutWeight x (Finset.univ.filter fun j => j < i) = 2 :=
        cutWeight_lt_eq_two ht hbot
      simp only [htop, hbot, ↓reduceIte]
      linarith

/-- Sum of edge weights from smaller vertices in the order. -/
theorem sum_lt_eq {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i : V, i ≠ ⊤ →
      FractionalCuts.cutWeight x (Finset.univ.filter fun j => j ≤ i) = 2)
    (j : V) :
    (∑ i ∈ Finset.univ.filter (fun i => i < j), x i j) =
      if j = ⊥ then 0 else if j = ⊤ then 2 else 1 := by
  have hsym :
      (∑ i ∈ Finset.univ.filter (fun i => i < j), x i j) =
        ∑ i ∈ Finset.univ.filter (fun i => i < j), x j i :=
    Finset.sum_congr rfl fun i _ => hx.symm i j
  rw [hsym]
  have hadd := sum_gt_add_sum_lt hx j
  have hgt := sum_gt_eq hx ht j
  by_cases hbot : j = ⊥
  · subst hbot
    simp only [bot_ne_top', ↓reduceIte] at hgt ⊢
    linarith
  · by_cases htop : j = ⊤
    · subst htop
      simp only [bot_ne_top'.symm, ↓reduceIte] at hgt ⊢
      linarith
    · simp only [hbot, htop, ↓reduceIte] at hgt ⊢
      linarith

/-- Doubly stochastic assignment matrix for a tight-chain subtour point. -/
noncomputable def prefixMatrix (x : V → V → ℝ) : Matrix V V ℝ := fun i j =>
  if src i < dst j then
    x (src i) (dst j) /
      ((if src i = ⊥ then (2 : ℝ) else 1) * (if dst j = ⊤ then (2 : ℝ) else 1))
  else 0

/-- The assignment matrix of a tight-chain subtour point is doubly stochastic. -/
theorem prefixMatrix_mem_doublyStochastic {x : V → V → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i : V, i ≠ ⊤ →
      FractionalCuts.cutWeight x (Finset.univ.filter fun j => j ≤ i) = 2) :
    prefixMatrix x ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold prefixMatrix
    split_ifs <;> first | exact le_rfl | exact div_nonneg (hx.nonneg _ _) (by norm_num)
  · intro i
    let u : V := src i
    let du : ℝ := if u = ⊥ then 2 else 1
    let f : V → ℝ := fun v => (if u < v then x u v else 0) / du
    have hfbot : f ⊥ = 0 := by simp [f]
    have hterm :
        ∀ j : V, prefixMatrix x i j = f (dst j) / (if dst j = ⊤ then (2 : ℝ) else 1) := by
      intro j
      unfold prefixMatrix
      dsimp only [f, u, du]
      by_cases hlt : src i < dst j
      · rw [if_pos hlt, if_pos hlt, div_div]
      · rw [if_neg hlt, if_neg hlt, zero_div, zero_div]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), sum_dst_div hfbot]
    dsimp only [f]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, ← Finset.sum_filter, sum_gt_eq hx ht u]
    have hu_ne : u ≠ ⊤ := src_ne_top i
    dsimp only [du]
    by_cases hubot : u = ⊥ <;> simp [hu_ne, hubot, bot_ne_top']
  · intro j
    let v : V := dst j
    let dv : ℝ := if v = ⊤ then 2 else 1
    let g : V → ℝ := fun u => (if u < v then x u v else 0) / dv
    have hgtop : g ⊤ = 0 := by simp [g]
    have hterm :
        ∀ i : V, prefixMatrix x i j = g (src i) / (if src i = ⊥ then (2 : ℝ) else 1) := by
      intro i
      unfold prefixMatrix
      dsimp only [g, v, dv]
      by_cases hlt : src i < dst j
      · rw [if_pos hlt, if_pos hlt, div_div, mul_comm]
      · rw [if_neg hlt, if_neg hlt, zero_div, zero_div]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), sum_src_div hgtop]
    dsimp only [g]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, ← Finset.sum_filter, sum_lt_eq hx ht v]
    have hv_ne : v ≠ ⊥ := dst_ne_bot j
    dsimp only [dv]
    by_cases hvtop : v = ⊤ <;> simp [hv_ne, hvtop, bot_ne_top'.symm]

omit [OrderBot V] [OrderTop V] [Nontrivial V] in
private lemma objective_eq_sum_lt {x c : V → V → ℝ}
    (hx : FractionalCuts.SubtourFeasible x) (hc : ∀ u v, c u v = c v u) :
    FractionalCuts.objective c x =
      ∑ u : V, ∑ v : V, if u < v then c u v * x u v else 0 := by
  have hsplit :
      (∑ u : V, ∑ v : V, c u v * x u v) =
        (∑ u : V, ∑ v : V, if u < v then c u v * x u v else 0) +
          (∑ u : V, ∑ v : V, if v < u then c u v * x u v else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hx.diag_zero u]
    · simp [hgt, not_lt_of_gt hgt]
  have hswap :
      (∑ u : V, ∑ v : V, if v < u then c u v * x u v else 0) =
        ∑ u : V, ∑ v : V, if u < v then c u v * x u v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hc v u, hx.symm v u]
  unfold FractionalCuts.objective
  rw [hsplit, hswap]
  ring

private lemma sum_prefixMatrix_mul_cost {x c : V → V → ℝ}
    (hx : FractionalCuts.SubtourFeasible x) (hc : ∀ u v, c u v = c v u) :
    (∑ i : V, ∑ j : V, prefixMatrix x i j * c (src i) (dst j)) =
      FractionalCuts.objective c x := by
  have hinner :
      ∀ i : V,
        (∑ j : V, prefixMatrix x i j * c (src i) (dst j)) =
          (∑ v : V, if src i < v then c (src i) v * x (src i) v else 0) /
            (if src i = ⊥ then (2 : ℝ) else 1) := by
    intro i
    let u : V := src i
    let du : ℝ := if u = ⊥ then 2 else 1
    let f : V → ℝ := fun v => (if u < v then c u v * x u v else 0) / du
    have hfbot : f ⊥ = 0 := by simp [f]
    have hterm :
        ∀ j : V,
          prefixMatrix x i j * c (src i) (dst j) =
            f (dst j) / (if dst j = ⊤ then (2 : ℝ) else 1) := by
      intro j
      unfold prefixMatrix
      dsimp only [f, u, du]
      by_cases hlt : src i < dst j
      · rw [if_pos hlt, if_pos hlt]
        ring
      · rw [if_neg hlt, if_neg hlt]
        ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), sum_dst_div hfbot]
    dsimp only [f, u, du]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  let g : V → ℝ := fun u => ∑ v : V, if u < v then c u v * x u v else 0
  have hgtop : g ⊤ = 0 := by
    simp [g]
  change (∑ i : V, g (src i) / (if src i = ⊥ then (2 : ℝ) else 1)) =
    FractionalCuts.objective c x
  rw [sum_src_div hgtop, objective_eq_sum_lt hx hc]

/-- Each matched source precedes its destination. The mean edge weights equal the subtour point. -/
theorem exists_prefix_assignment {x : V → V → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i : V, i ≠ ⊤ →
      FractionalCuts.cutWeight x (Finset.univ.filter fun j => j ≤ i) = 2) :
    ∃ w : Equiv.Perm V → ℝ,
      (∀ σ, 0 ≤ w σ) ∧
      (∑ σ, w σ = 1) ∧
      (∀ σ, 0 < w σ → ∀ i, src i < dst (σ i)) ∧
      (∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
        ∑ σ, w σ * ∑ i, c (src i) (dst (σ i)) = FractionalCuts.objective c x) := by
  have hA : prefixMatrix x ∈ doublyStochastic ℝ V :=
    prefixMatrix_mem_doublyStochastic hx ht
  obtain ⟨w, hw0, hw1, hwA⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
  have hA_apply (i j : V) :
      (∑ σ : Equiv.Perm V, w σ * σ.permMatrix ℝ i j) = prefixMatrix x i j := by
    calc
      (∑ σ : Equiv.Perm V, w σ * σ.permMatrix ℝ i j) =
          (∑ σ : Equiv.Perm V, w σ • σ.permMatrix ℝ) i j := by
        simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      _ = prefixMatrix x i j := congrFun (congrFun hwA i) j
  refine ⟨w, hw0, hw1, ?_, ?_⟩
  · intro σ hσ i
    have hpos : 0 < prefixMatrix x i (σ i) := by
      rw [← hA_apply i (σ i)]
      refine lt_of_lt_of_le ?_
        (Finset.single_le_sum (f := fun τ : Equiv.Perm V => w τ * τ.permMatrix ℝ i (σ i))
          (fun τ _ => mul_nonneg (hw0 τ)
            (nonneg_of_mem_doublyStochastic permMatrix_mem_doublyStochastic))
          (Finset.mem_univ σ))
      simpa [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] using hσ
    by_contra hnot
    simp [prefixMatrix, hnot] at hpos
  · intro c hc
    have hperm (σ : Equiv.Perm V) (i : V) :
        c (src i) (dst (σ i)) = ∑ j : V, σ.permMatrix ℝ i j * c (src i) (dst j) := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, eq_comm]
    calc
      (∑ σ : Equiv.Perm V, w σ * ∑ i : V, c (src i) (dst (σ i))) =
          ∑ σ : Equiv.Perm V, ∑ i : V, ∑ j : V,
            w σ * σ.permMatrix ℝ i j * c (src i) (dst j) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hperm σ i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = ∑ i : V, ∑ j : V,
            (∑ σ : Equiv.Perm V, w σ * σ.permMatrix ℝ i j) * c (src i) (dst j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
      _ = ∑ i : V, ∑ j : V, prefixMatrix x i j * c (src i) (dst j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hA_apply i j]
      _ = FractionalCuts.objective c x := sum_prefixMatrix_mul_cost hx hc

end ChainMatrix

#print axioms sum_gt_eq
#print axioms sum_lt_eq
#print axioms prefixMatrix_mem_doublyStochastic
#print axioms exists_prefix_assignment

end TightChain
