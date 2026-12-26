import FullExchange
import GeodesicMass

/-!
# Positions for an additional city at a unique optimum

Every positive pair through the added city meets every other such pair.
One row can supply a whole unit, or three pairs form a triangle.
At denominator two one row always suffices.
-/

namespace FractionalCuts
open Finset PairMeanCost
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {y : V → V → ℝ}

omit [DecidableEq V] in
private theorem star_mass (hs : ∀ i j, y i j = y j i) (hd : ∀ i, y i i = 0)
    (hn : ∀ i j, 0 ≤ y i j) (a : V) : 2 * (∑ i, y a i) ≤ ∑ i, ∑ j, y i j := by
  classical
  rw [two_mul,← add_sum_erase univ (fun i => ∑ j, y i j) (mem_univ a)]
  apply add_le_add le_rfl
  rw [← add_sum_erase univ (y a) (mem_univ a),hd,zero_add]
  exact sum_le_sum fun i _ => (hs a i).le.trans
    (single_le_sum (fun j _ => hn i j) (mem_univ a))

omit [DecidableEq V] in
private theorem triangle_mass (hs : ∀ i j, y i j = y j i) (hn : ∀ i j, 0 ≤ y i j)
    {a b p : V} (hab : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p) :
    2 * (y a b + y a p + y b p) ≤ ∑ i, ∑ j, y i j := by
  classical
  have row (i : V) {j k : V} (h : j ≠ k) : y i j + y i k ≤ ∑ l, y i l := by
    rw [← add_sum_erase univ (y i) (mem_univ j)]
    exact add_le_add le_rfl (single_le_sum (fun l _ => hn i l) (mem_erase.mpr ⟨h.symm,mem_univ _⟩))
  have hsum := sum_le_sum_of_subset_of_nonneg (subset_univ ({a,b,p} : Finset V))
    (f := fun i => ∑ j, y i j) (fun i _ _ => sum_nonneg fun j _ => hn i j)
  simp only [sum_insert (by simp [hab,hap] : a ∉ ({b,p} : Finset V)),
    sum_insert (by simp [hbp] : b ∉ ({p} : Finset V)),sum_singleton] at hsum
  linarith [row a hbp,row b hap,row p hab,hs b a,hs p a,hs p b]

/-- For intersecting pairs, total unordered weight one can be detected
in one row or on three distinct cities. -/
private theorem intersect_mass (hs : ∀ i j, y i j = y j i) (hd : ∀ i, y i i = 0)
    (hn : ∀ i j, 0 ≤ y i j)
    (hi : ∀ a b p q, 0 < y a b → 0 < y p q → a = p ∨ a = q ∨ b = p ∨ b = q) :
    (2 ≤ ∑ i, ∑ j, y i j) ↔
      (∃ a, 1 ≤ ∑ b, y a b) ∨
        ∃ a b p, a ≠ b ∧ a ≠ p ∧ b ≠ p ∧ 1 ≤ y a b + y a p + y b p := by
  refine ⟨fun h => ?_,?_⟩
  · by_cases hh : ∃ i, 1 ≤ ∑ j, y i j
    · exact .inl hh
    push_neg at hh
    have hp : ∃ a b, 0 < y a b := by
      by_contra! he
      have h0 : (∑ i, ∑ j, y i j) ≤ 0 := sum_nonpos fun i _ => sum_nonpos fun j _ => he i j
      linarith
    obtain ⟨a,b,hab⟩ := hp
    have hnab : a ≠ b := fun h => by subst b; simp [hd] at hab
    have hsum : 1 + y a b ≤ (∑ j, y a j) + ∑ j, y b j := by
      let S := (univ.erase a).erase b
      have hmain : (∑ i, ∑ j, y i j) =
          (∑ j, y a j) + ((∑ j, y b j) + ∑ i ∈ S, ∑ j, y i j) := by
        rw [← add_sum_erase univ (fun i => ∑ j, y i j) (mem_univ a),
          ← add_sum_erase _ (fun i => ∑ j, y i j) (show b ∈ univ.erase a by simp [hnab.symm])]
      have hout : (∑ i ∈ S, ∑ j, y i j) = ∑ i ∈ S, (y a i + y b i) := by
        refine sum_congr rfl fun i hi' => ?_
        obtain ⟨hib,hia⟩ := mem_erase.mp hi'
        have hia' := (mem_erase.mp hia).1
        rw [← add_sum_erase univ (y i) (mem_univ a),
          ← add_sum_erase _ (y i) (show b ∈ univ.erase a by simp [hnab.symm])]
        have hz : ∑ j ∈ S, y i j = 0 := by
          refine sum_eq_zero fun j hj => le_antisymm (le_of_not_gt fun hij => ?_) (hn i j)
          obtain ⟨hjb,hja⟩ := mem_erase.mp hj
          rcases hi i j a b hij hab with h | h | h | h
          · exact hia' h
          · exact hib h
          · exact (mem_erase.mp hja).1 h
          · exact hjb h
        rw [show (univ.erase a).erase b = S from rfl,hz,add_zero,hs i a,hs i b]
      have hex (i : V) : ∑ j, y i j = y i a + (y i b + ∑ j ∈ S, y i j) := by
        rw [← add_sum_erase univ (y i) (mem_univ a),
          ← add_sum_erase _ (y i) (show b ∈ univ.erase a by simp [hnab.symm])]
      rw [hout,sum_add_distrib] at hmain
      linarith [hex a,hex b,hd a,hd b,hs b a]
    have hrow (i j : V) (h : y i j < ∑ k, y i k) : ∃ p, p ≠ j ∧ 0 < y i p := by
      rw [← add_sum_erase univ (y i) (mem_univ j)] at h
      by_contra! hn'
      have hle : (∑ k ∈ univ.erase j, y i k) ≤ 0 :=
        sum_nonpos fun k hk => hn' k (mem_erase.mp hk).1
      linarith
    obtain ⟨p,hpb,hap⟩ := hrow a b (by linarith [hh b])
    obtain ⟨q,hqa,hbq⟩ := hrow b a (by linarith [hh a,hs b a])
    have he : p = q := by
      rcases hi a p b q hap hbq with h | h | h | h
      · contradiction
      · exact (hqa h.symm).elim
      · contradiction
      · exact h
    subst q
    have hbound (i j : V) (hij : i ≠ j) (hip : i ≠ p) (hjp : j ≠ p)
        (h : 0 < y j p) : ∑ k, y i k = y i j + y i p := by
      rw [← add_sum_erase univ (y i) (mem_univ j)]
      congr 1
      apply sum_eq_single_of_mem p (by simp [hjp.symm])
      intro k hk hkp
      refine le_antisymm (le_of_not_gt fun hik => ?_) (hn i k)
      rcases hi i k j p hik h with h | h | h | h
      · contradiction
      · contradiction
      · exact (mem_erase.mp hk).1 h
      · contradiction
    right
    refine ⟨a,b,p,hnab,hqa.symm,hpb.symm,?_⟩
    rw [hbound a b hnab hqa.symm hpb.symm hbq,
      hbound b a hnab.symm hpb.symm hqa.symm hap,hs b a] at hsum
    linarith
  rintro (⟨a,h⟩ | ⟨a,b,p,hab,hap,hbp,h⟩)
  · linarith [star_mass hs hd hn a]
  linarith [triangle_mass hs hn hab hap hbp]

variable {x : V → V → ℝ}
variable (hn : 2 ≤ Fintype.card V)
variable (c : Option V → Option V → ℝ)
variable (hs : ∀ i j, c i j = c j i)
variable (ht : ∀ i j, c (some i) (some j) ≤ c none (some i) + c none (some j))
variable (hx : SubtourFeasible x) {d : ℕ} (hd : NatScaled d x)
variable (hmin : ∀ z, SubtourFeasible z → NatScaled d z →
    objective (fun i j => c (some i) (some j)) z ≤
      objective (fun i j => c (some i) (some j)) x → z = x)

include hn hs ht hx hd hmin in
/-- An old unique optimum gives a star or triangle test for insertion.
For unrestricted real weights take d = 0. -/
theorem unique_insertion_iff :
    (∃ y, SubtourFeasible y ∧ NatScaled d y ∧
      objective c y ≤ objective (fun i j => c (some i) (some j)) x) ↔
      (∃ a, 1 ≤ ∑ i, through c x a i) ∨
        ∃ a b p, a ≠ b ∧ a ≠ p ∧ b ≠ p ∧
          1 ≤ through c x a b + through c x a p + through c x b p := by
  let f := fun i : V => c none (some i)
  let C := fun i j : V => c (some i) (some j)
  have hl (z : V → V → ℝ) (hz : SubtourFeasible z) (hzd : NatScaled d z) :
      objective C x ≤ objective C z := by
    by_contra! h
    exact h.ne (congrArg (objective C) (hmin z hz hzd h.le))
  have hs' (i j : V) : through c x i j = through c x j i := by
    unfold through
    rw [hs (some i) (some j),hx.symm i j,add_comm]
  have hd' (i : V) : through c x i i = 0 := by simp [through,hx.diag_zero]
  have hn' (i j : V) : 0 ≤ through c x i j := by
    unfold through
    split
    · exact hx.nonneg i j
    · exact le_rfl
  have hpos {i j} (h : 0 < through c x i j) : 0 < x i j ∧ C i j = f i + f j := by
    unfold through at h
    split at h
    · exact ⟨h,by assumption⟩
    · exact (lt_irrefl _ h).elim
  have hi (a b p q : V) (hab : 0 < through c x a b) (hpq : 0 < through c x p q) :
      a = p ∨ a = q ∨ b = p ∨ b = q :=
    no_common_point (c := C) (f := f) hx hd (fun _ _ => hs _ _) hmin ht
      (hpos hab).1 (hpos hpq).1 (hpos hab).2 (hpos hpq).2
  rw [free_insertion_iff hn d _ c hs ht hl,← intersect_mass hs' hd' hn' hi]
  constructor
  · rintro ⟨z,hz,hzd,he,hy⟩
    rwa [hmin z hz hzd he.le] at hy
  exact fun h => ⟨x,hx,hd,rfl,h⟩

include hn hs ht hx hd hmin in
/-- At denominator one or two, a triangle of weight one already
contains a star of weight one. -/
theorem star_insertion_iff (hd' : 0 < d) (hu : d ≤ 2) :
    (∃ y, SubtourFeasible y ∧ NatScaled d y ∧
      objective c y ≤ objective (fun i j => c (some i) (some j)) x) ↔
      ∃ a, 1 ≤ ∑ i, through c x a i := by
  rw [unique_insertion_iff hn c hs ht hx hd hmin]
  refine ⟨?_,Or.inl⟩
  rintro (h | ⟨a,b,p,hab,hap,hbp,h⟩)
  · exact h
  have hy (i j) : 0 ≤ through c x i j := by
    unfold through
    split
    · exact hx.nonneg i j
    · exact le_rfl
  have hscaled (i j) : ∃ k : ℕ, (d : ℝ) * through c x i j = k := by
    unfold through
    split
    · exact hd i j
    · exact ⟨0,by simp⟩
  have he (i j) : through c x i j = through c x j i := by
    unfold through
    rw [hs (some i) (some j),hx.symm i j,add_comm]
  by_contra! hlt
  have hpair (i j k : V) (hjk : j ≠ k) :
      through c x i j + through c x i k < 1 := by
    have H := hlt i
    rw [← add_sum_erase univ (through c x i) (mem_univ j)] at H
    exact lt_of_le_of_lt (add_le_add le_rfl (single_le_sum (fun l _ => hy i l)
      (mem_erase.mpr ⟨hjk.symm,mem_univ _⟩))) H
  have h₁ := hpair a b p hbp
  have h₂ := hpair b a p hap
  have h₃ := hpair p a b hab
  rw [he b a] at h₂
  rw [he p a,he p b] at h₃
  obtain ⟨u,hx'⟩ := hscaled a b
  obtain ⟨v,hy'⟩ := hscaled a p
  obtain ⟨w,hz'⟩ := hscaled b p
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd'
  have h₄ : u + v < d := by
    exact_mod_cast (show (u : ℝ) + v < d by linarith [mul_lt_mul_of_pos_left h₁ hdp])
  have h₅ : u + w < d := by
    exact_mod_cast (show (u : ℝ) + w < d by linarith [mul_lt_mul_of_pos_left h₂ hdp])
  have h₆ : v + w < d := by
    exact_mod_cast (show (v : ℝ) + w < d by linarith [mul_lt_mul_of_pos_left h₃ hdp])
  have h₇ : d ≤ u + v + w := by
    exact_mod_cast (show (d : ℝ) ≤ u + (v : ℝ) + w by linarith [mul_le_mul_of_nonneg_left h hdp.le])
  omega

#print axioms unique_insertion_iff
#print axioms star_insertion_iff

end
end FractionalCuts
