import SelectedCutTours
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Max

namespace SelectedCutTours
open TSPRealTours

variable {V I : Type*}

/-- A finite minimum can tolerate a small perturbation. Every optimum
of the perturbed objective also minimizes the original objective. -/
theorem finite_tie_break {α : Type*} (P : Finset α) (hP : P.Nonempty) (f g : α → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ P,
      (∀ z ∈ P, f t + ε * g t ≤ f z + ε * g z) → ∀ z ∈ P, f t ≤ f z := by
  classical
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image P f hP
  let B := P.filter (fun t => f a < f t ∧ g t < g a)
  let ratio := fun t => (f t - f a) / (g a - g t)
  obtain ⟨ε,hε,hεB⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ B, ε < ratio t := by
    by_cases h : B.Nonempty
    · obtain ⟨b,hb,hbmin⟩ := Finset.exists_min_image B ratio h
      obtain ⟨_,hf,hg⟩ := Finset.mem_filter.mp hb
      have hp : 0 < ratio b := div_pos (sub_pos.mpr hf) (sub_pos.mpr hg)
      exact ⟨_,half_pos hp,fun t ht => (half_lt_self hp).trans_le (hbmin t ht)⟩
    · exact ⟨1,one_pos,fun t ht => (h ⟨t,ht⟩).elim⟩
  refine ⟨ε,hε,fun t ht h z hz => le_trans ?_ (hmin z hz)⟩
  by_contra! hft
  have h' := h a ha
  have hgt : g t < g a := by
    by_contra! hle
    linarith only [hft,h',mul_le_mul_of_nonneg_left hle hε.le]
  have hratio := (lt_div_iff₀ (sub_pos.mpr hgt)).mp
    (hεB t (Finset.mem_filter.mpr ⟨ht,hft,hgt⟩))
  linarith only [h',hratio]

private theorem add_path (c w : V → V → ℝ) (ε : ℝ) (r : V) (l : List V) (z : V) :
    pathCost (fun i j => c i j + ε * w i j) r l z =
    pathCost c r l z + ε * pathCost w r l z := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    simp only [pathCost, ih]
    ring

/-- One positive perturbation preserves optimality on all anchored tours. -/
theorem tour_tie_break [Fintype V] (c w : V → V → ℝ) (r : V) :
    ∃ (ε : ℝ) (l : List V), 0 < ε ∧ IsTour r l ∧
      (∀ t, IsTour r t → pathCost c r l r ≤ pathCost c r t r) ∧
      (∀ t, IsTour r t → pathCost (fun i j => c i j + ε * w i j) r l r ≤
        pathCost (fun i j => c i j + ε * w i j) r t r) := by
  classical
  let q := (Finset.univ.erase r).toList
  let P := q.permutations.toFinset
  have hn : q.Nodup := Finset.nodup_toList _
  have hm (v : V) : v ∈ q ↔ v ≠ r := by simp [q]
  have hP (t : List V) : t ∈ P ↔ IsTour r t := by
    simp only [P,List.mem_toFinset,List.mem_permutations]
    constructor
    · intro hp
      exact ⟨hp.nodup_iff.mpr hn,fun h => (hm _).mp (hp.mem_iff.mp h) rfl,
        fun v => or_iff_not_imp_left.mpr (fun h => hp.mem_iff.mpr ((hm v).mpr h))⟩
    · intro h
      apply (List.perm_ext_iff_of_nodup h.1 hn).mpr
      intro v
      rw [hm]
      exact ⟨fun hv eq => h.2.1 (eq ▸ hv), fun hv => (h.2.2 v).resolve_left hv⟩
  have hne : P.Nonempty := ⟨q,by simp [P]⟩
  let f := fun l => pathCost c r l r
  let g := fun l => pathCost w r l r
  obtain ⟨ε,hε,horig⟩ := finite_tie_break P hne f g
  obtain ⟨l,hl,hmin⟩ := Finset.exists_min_image P (fun t => f t + ε * g t) hne
  refine ⟨ε,l,hε,(hP _).mp hl,fun t ht => horig l hl hmin t ((hP _).mpr ht),?_⟩
  intro t ht
  rw [add_path, add_path]
  exact hmin t ((hP _).mpr ht)

private theorem compatible_penalty (s : I → V → Bool) (F : Finset I)
    (hcomp : ∀ i ∈ F, ∀ j ∈ F, ∀ a b x y,
      s i a = false → s i x = false → s i b = true → s i y = true →
      s j a = s j x ∨ s j b = s j y)
    {i : I} (hi : i ∈ F) (a b x y : V)
    (ha : s i a = false) (hx : s i x = false)
    (hb : s i b = true) (hy : s i y = true) :
    let w := fun u v => ∑ j ∈ F, if s j u = s j v then (0 : ℝ) else 1
    w a x + w b y < w a b + w x y := by
  dsimp only
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro j hj
    have h := hcomp i hi j hj a b x y ha hx hb hy
    cases h₁ : s j a <;> cases h₂ : s j b <;> cases h₃ : s j x <;> cases h₄ : s j y <;>
      norm_num [h₁,h₂,h₃,h₄] at h ⊢
  · exact ⟨i,hi,by norm_num [ha,hx,hb,hy]⟩

/-- For compatible splits with weak margins, one common optimum satisfies
the two directional bounds and the total bound at every split.
Each split can have a different set of dirty vertices. -/
theorem simultaneous_weak_cuts [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u)
    (s : I → V → Bool) (F : Finset I) (D : I → Finset V) (r : V)
    (hcomp : ∀ i ∈ F, ∀ j ∈ F, ∀ a b x y,
      s i a = false → s i x = false → s i b = true → s i y = true →
      s j a = s j x ∨ s j b = s j y)
    (hg : ∀ i ∈ F, ∀ a b x y,
      s i a = false → s i x = false → s i b = true → s i y = true →
      a ∉ D i → b ∉ D i → x ∉ D i → y ∉ D i →
      a ≠ x → b ≠ y → c a x + c b y ≤ c a b + c x y) :
    ∃ l : List V, IsTour r l ∧ (∀ t, IsTour r t → pathCost c r l r ≤ pathCost c r t r) ∧
      ∀ i ∈ F,
        ((entries (s i) r l).filter (fun e => e.1 ∉ D i ∧ e.2 ∉ D i)).card ≤ 1 ∧
        ((entries (s i)ᶜ r l).filter (fun e => e.1 ∉ D i ∧ e.2 ∉ D i)).card ≤ 1 ∧
        crossing (s i) r l r ≤ 2 * (D i).card + 2 := by
  let w := fun u v => ∑ j ∈ F, if s j u = s j v then (0 : ℝ) else 1
  obtain ⟨ε,l,hε,ht,ho,hopt⟩ := tour_tie_break c w r
  let d := fun u v => c u v + ε * w u v
  have hds (u v : V) : d u v = d v u := by
    dsimp only [d,w]
    rw [hs u v]
    congr 2
    exact Finset.sum_congr rfl (fun j _ => by simp only [eq_comm (a := s j u)])
  refine ⟨l,ht,ho,fun i hi => ?_⟩
  have hgain : ∀ a b x y, s i a = false → s i x = false → s i b = true → s i y = true →
      a ∉ D i → b ∉ D i → x ∉ D i → y ∉ D i →
      a ≠ x → b ≠ y → d a x + d b y < d a b + d x y := by
    intro a b x y ha hx hb hy da db dx dy hax hby
    have hw : w a x + w b y < w a b + w x y :=
      compatible_penalty s F hcomp hi a b x y ha hx hb hy
    dsimp only [d]
    linarith only [hg i hi a b x y ha hx hb hy da db dx dy hax hby,
      mul_lt_mul_of_pos_left hw hε]
  refine ⟨clean_entries_le_one d hds (s i) r l ht (D i) hgain hopt, ?_,
    crossing_bound d hds (s i) r l ht (D i) hgain hopt⟩
  apply clean_entries_le_one d hds (s i)ᶜ r l ht (D i) _ hopt
  intro a b x y ha hx hb hy da db dx dy hax hby
  simp at ha hx hb hy
  rw [add_comm (d a x), hds a b, hds x y]
  exact hgain b a y x hb hy ha hx db da dy dx hby hax

#print axioms finite_tie_break
#print axioms tour_tie_break
#print axioms simultaneous_weak_cuts

end SelectedCutTours
