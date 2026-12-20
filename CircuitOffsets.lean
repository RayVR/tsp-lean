import ChordFlows

/-!
# Edge values on a partition into circuits

The permutation can have more than one cycle.
The two visits to a vertex have the same change in the edge value.
-/

namespace RailBridge.Chords
open Finset
variable {V I K : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Field K] [CharP K 2] {R : Equiv.Perm (V × Bool)}
    {tag : V × Bool → I} {p : V × Bool → K} {s : V → K} {a b : I → K} {f h : V → K}

def Label (tag : V × Bool → I) (p : V × Bool → K) (a : I → K) (e : V × Bool) :=
  p e + a (tag e)

def Fits (R : Equiv.Perm (V × Bool)) (tag : V × Bool → I) (p : V × Bool → K)
    (a : I → K) (f h : V → K) : Prop :=
  ∀ e, h (R e).1 - h e.1 = Label tag p a (R e) * (f (R e).1 - f e.1)

def portSum (tag : V × Bool → I) (s f : V → K) (i : I) : K :=
  ∑ e ∈ univ.filter (fun e => tag e = i), s e.1 * f e.1

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [CharP K 2] in
theorem label_step (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    (a : I → K) (e : V × Bool) :
    Label tag p a (R e) - Label tag p a e = s e.1 := by
  simp only [Label, ht, add_sub_add_right_eq_sub, hp]

end RailBridge.Chords

/-!
# Zero port sums on each circuit

On each circuit, the sum of differences along the permutation is zero.
Thus `portSum` is zero for the constant function `1` and for each `Fits` pair.
-/

namespace RailBridge.Chords
open Finset
variable {V I K : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Field K] [CharP K 2] {R : Equiv.Perm (V × Bool)}
    {tag : V × Bool → I} {p : V × Bool → K} {s : V → K} {a b : I → K} {f h : V → K}

omit [DecidableEq V] [Fintype I] [CharP K 2] in
private lemma sum_step_zero (ht : ∀ e, tag (R e) = tag e) (y : V × Bool → K) (i : I) :
    ∑ e ∈ univ.filter (fun e => tag e = i), (y (R e) - y e) = 0 := by
  rw [sum_sub_distrib, sum_filter, sum_filter, sub_eq_zero]
  rw [← Equiv.sum_comp R (fun e => if tag e = i then y e else 0)]
  exact sum_congr rfl fun e _ => by rw [ht e]

omit [DecidableEq V] [Fintype I] [CharP K 2] in
theorem portSum_one (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1) (i : I) :
    portSum tag s (fun _ => 1) i = 0 := by
  rw [portSum, ← sum_step_zero ht p i]
  exact sum_congr rfl fun e _ => by rw [mul_one, hp e]

omit [DecidableEq V] [Fintype I] [CharP K 2] in
theorem Fits.portSum_zero (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    (ha : Fits R tag p a f h) (i : I) :
    portSum tag s f i = 0 := by
  let y : V × Bool → K := fun e => Label tag p a e * f e.1 - h e.1
  rw [portSum, ← sum_step_zero ht y i]
  refine sum_congr rfl fun e _ => ?_
  have h1 := label_step ht hp a e
  have h2 := ha e
  dsimp only [y]
  linear_combination -f e.1 * h1 + h2

#print axioms portSum_one
#print axioms Fits.portSum_zero

end RailBridge.Chords

/-!
# Orthogonality of solutions on a partition into circuits

Two solutions of `Fits` for two tag offsets give a zero sum on the tag classes.
-/

namespace RailBridge.Chords
open Finset
variable {V I K : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Field K] [CharP K 2] {R : Equiv.Perm (V × Bool)}
    {tag : V × Bool → I} {p : V × Bool → K} {s : V → K} {a b : I → K} {f h : V → K}

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [CharP K 2] in
private lemma fit_shift (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    (ha : Fits R tag p a f h) (e : V × Bool) :
    Label tag p a (R e) * f (R e).1 - h (R e).1 =
      (Label tag p a e * f e.1 - h e.1) + s e.1 * f e.1 := by
  have h1 := label_step ht hp a e
  have h2 := ha e
  linear_combination f e.1 * h1 - h2

omit [DecidableEq V] [Fintype I] [DecidableEq I] in
private lemma sum_vertex_zero (r : V → K) :
    (∑ e : V × Bool, r e.1) = 0 := by
  rw [Fintype.sum_prod_type]
  exact sum_eq_zero fun v _ => by
    rw [Fintype.sum_bool, CharTwo.add_self_eq_zero]

omit [DecidableEq V] in
theorem Fits.orthogonal (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    (ha : Fits R tag p a f h) {g k : V → K} (hb : Fits R tag p b g k) :
    (∑ i, (a i - b i) * portSum tag s (fun v => f v * g v) i) = 0 := by
  let y : V × Bool → K := fun e => Label tag p a e * f e.1 - h e.1
  let y' : V × Bool → K := fun e => Label tag p b e * g e.1 - k e.1
  let r : V → K := fun v =>
    (s v * f v) * (s v * g v) - h v * (s v * g v) - k v * (s v * f v)
  have hdiff : ∀ e, y (R e) * y' (R e) - y e * y' e =
      (a (tag e) - b (tag e)) * (s e.1 * (f e.1 * g e.1)) + r e.1 := by
    intro e
    have hy : y (R e) = y e + s e.1 * f e.1 := fit_shift ht hp ha e
    have hy' : y' (R e) = y' e + s e.1 * g e.1 := fit_shift ht hp hb e
    have hp2 : p e + p e = 0 := CharTwo.add_self_eq_zero (p e)
    have hab : a (tag e) + b (tag e) = a (tag e) - b (tag e) := (CharTwo.sub_eq_add _ _).symm
    rw [hy, hy']
    dsimp only [y, y', r, Label]
    linear_combination (s e.1 * f e.1 * g e.1) * hp2 + (s e.1 * f e.1 * g e.1) * hab
  have hteles : (∑ e, (y (R e) * y' (R e) - y e * y' e)) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp R fun e => y e * y' e, sub_self]
  have hsum : (∑ e, (a (tag e) - b (tag e)) * (s e.1 * (f e.1 * g e.1))) = 0 := by
    have h1 : (∑ e, ((a (tag e) - b (tag e)) * (s e.1 * (f e.1 * g e.1)) + r e.1)) = 0 := by
      simpa only [hdiff] using hteles
    rw [sum_add_distrib, sum_vertex_zero r, add_zero] at h1
    exact h1
  calc
    (∑ i, (a i - b i) * portSum tag s (fun v => f v * g v) i)
        = ∑ i, ∑ e ∈ univ.filter (fun e => tag e = i),
            (a (tag e) - b (tag e)) * (s e.1 * (f e.1 * g e.1)) := by
          refine sum_congr rfl fun i _ => ?_
          rw [portSum, mul_sum]
          refine sum_congr rfl fun e he => ?_
          rw [(mem_filter.mp he).2]
    _ = ∑ e, (a (tag e) - b (tag e)) * (s e.1 * (f e.1 * g e.1)) :=
          sum_fiberwise univ tag fun e => (a (tag e) - b (tag e)) * (s e.1 * (f e.1 * g e.1))
    _ = 0 := hsum

#print axioms Fits.orthogonal

noncomputable def marks (tag : V × Bool → I) (s : V → K) (i : I) : Finset (V × Bool) := by
  classical
  exact univ.filter fun e => tag e = i ∧ s e.1 ≠ 0

def Linked (tag : V × Bool → I) (s : V → K) : Prop :=
  ∀ z : V → Bool, (∀ i, (marks tag s i).card ≤ 3 → ∀ e ∈ marks tag s i, ∀ d ∈ marks tag s i, z e.1 = z d.1) →
    ∀ v, s v ≠ 0 → ∀ u, s u ≠ 0 → z v = z u

def ByCircuit (R : Equiv.Perm (V × Bool)) (tag : V × Bool → I) : Prop :=
  ∀ z : V × Bool → Bool, (∀ e, z (R e) = z e) →
    ∀ e d, tag e = tag d → z e = z d

omit [DecidableEq V] [Fintype I] [CharP K 2] in
theorem mem_marks {i : I} {e : V × Bool} :
    e ∈ marks tag s i ↔ tag e = i ∧ s e.1 ≠ 0 := by
  simp [marks]

omit [DecidableEq V] [Fintype I] [CharP K 2] in
theorem portSum_marks (tag : V × Bool → I) (s f : V → K) (i : I) :
    portSum tag s f i = ∑ e ∈ marks tag s i, s e.1 * f e.1 := by
  classical
  unfold portSum
  symm
  apply sum_subset
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _, (mem_marks.mp he).1⟩
  intro e he hn
  have : s e.1 = 0 := by
    by_contra hz
    exact hn (mem_marks.mpr ⟨(mem_filter.mp he).2, hz⟩)
  rw [this, zero_mul]

omit [DecidableEq V] [Fintype I] [CharP K 2] in
theorem Linked.labels (hl : Linked tag s)
    (hf : ∀ i, (marks tag s i).card ≤ 3 → ∀ e ∈ marks tag s i, ∀ d ∈ marks tag s i, f e.1 = f d.1) :
    ∀ v, s v ≠ 0 → ∀ u, s u ≠ 0 → f v = f u := by
  classical
  intro v hv u hu
  have he := hl (fun w => decide (f w = f u))
    (fun i hi e he d hd => by simp [hf i hi e he d hd]) v hv u hu
  simpa using he

omit [DecidableEq V] [Fintype I] [CharP K 2] in
theorem Fits.constants (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    (hr : ByCircuit R tag)
    (hl : ∀ k : V → K, (∀ i, ∀ e ∈ marks tag s i, ∀ d ∈ marks tag s i, k e.1 = k d.1) →
      ∀ v, s v ≠ 0 → ∀ u, s u ≠ 0 → k v = k u)
    (hn : ∀ i, (marks tag s i).Nonempty)
    (hd : ∀ v, s v = 0 → Label tag p a (v, false) ≠ Label tag p a (v, true))
    (ha : Fits R tag p a f h)
    (hf : ∀ v, s v ≠ 0 → ∀ u, s u ≠ 0 → f v = f u) :
    ∀ v u, f v = f u ∧ h v = h u := by
  classical
  intro v u
  obtain ⟨r, hrm⟩ := hn (tag (v,false))
  have hrs := (mem_marks.mp hrm).2
  have hconst (w : V) (hw : s w ≠ 0) : f w = f r.1 := hf w hw r.1 hrs
  let y (e : V × Bool) := Label tag p a e * (f e.1 - f r.1) - h e.1
  have hy (e : V × Bool) : y (R e) = y e := by
    have hz : s e.1 * (f e.1 - f r.1) = 0 := by
      by_cases he : s e.1 = 0
      · rw [he, zero_mul]
      rw [hconst e.1 he, sub_self, mul_zero]
    dsimp only [y]
    linear_combination (f e.1 - f r.1) * label_step ht hp a e - ha e + hz
  have heq (e d : V × Bool) (he : tag e = tag d) : y e = y d := by
    have hc := hr (fun w => decide (y w = y d)) (fun w => by simp [hy w]) e d he
    simpa using hc
  have hmarks (i : I) (e : V × Bool) (he : e ∈ marks tag s i) :
      y e = - h e.1 := by simp [y, hconst e.1 (mem_marks.mp he).2]
  have hh : ∀ i, ∀ e ∈ marks tag s i, ∀ d ∈ marks tag s i, h e.1 = h d.1 := by
    intro i e he d hd
    have hec := heq e d ((mem_marks.mp he).1.trans (mem_marks.mp hd).1.symm)
    simpa only [hmarks i e he, hmarks i d hd, neg_inj] using hec
  have hall (e : V × Bool) : y e = - h r.1 := by
    obtain ⟨d, hm⟩ := hn (tag e)
    rw [heq e d (mem_marks.mp hm).1.symm, hmarks _ _ hm,
      hl h hh d.1 (mem_marks.mp hm).2 r.1 hrs]
  have hc (w : V) : f w = f r.1 ∧ h w = h r.1 := by
    have h0 := hall (w, false)
    have h1 := hall (w, true)
    dsimp only [y] at h0 h1
    have hfw : f w = f r.1 := by
      by_cases hsw : s w = 0
      · apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show
          (Label tag p a (w,false) - Label tag p a (w,true)) * (f w - f r.1) = 0 from
          by linear_combination h0 - h1)).resolve_left (sub_ne_zero.mpr (hd w hsw))
      exact hconst w hsw
    exact ⟨hfw, by simpa [hfw] using h0⟩
  exact ⟨(hc v).1.trans (hc u).1.symm, (hc v).2.trans (hc u).2.symm⟩

end RailBridge.Chords
