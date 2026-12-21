import MarkedSplice
import BinaryAvoidance

/-!
# Switches at marked pairs

Split each nonroot vertex into its two specified pairs of edges.
A switch changes the parity at the two halves of each selected vertex.
It does not change the root edges.
The test uses the labels that agree on each pair of edges.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}

/-- The first two entries at each vertex are the marked pair. -/
def Orders (g : E → Option V × Option V) (p : V → Fin 4 → E) : Prop :=
  ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g (some v)

def FixedPairs (p : V → Fin 4 → E) (z : E → ZMod 2) : Prop :=
  ∀ v, z (p v 0) = z (p v 1) ∧ z (p v 2) = z (p v 3)

def gapBit (p : V → Fin 4 → E) (z : E → ZMod 2) (v : V) : ZMod 2 :=
  z (p v 0) + z (p v 2)

def Switch (p : V → Fin 4 → E) (r : Fin 4 → E) (d : V → ZMod 2) (y : E → ZMod 2) : Prop :=
  (∀ i, y (r i) = 0) ∧ ∀ v, y (p v 0) + y (p v 1) = d v ∧ y (p v 2) + y (p v 3) = d v

private def place (o : V) (p : V → Fin 4 → E) (e : E) (v : Option V) : V × Bool :=
  match v with
  | none => (o, false)
  | some i => (i, decide (e = p i 0 ∨ e = p i 1))

private def splitAt (g : E → Option V × Option V) (o : V) (p : V → Fin 4 → E)
    (e : E) : (V × Bool) × (V × Bool) :=
  (place o p e (g e).1, place o p e (g e).2)

omit [Fintype V] in
private theorem places (hp : Orders g p) (o v : V) :
    place o p (p v 0) (some v) = (v,true) ∧ place o p (p v 1) (some v) = (v,true) ∧
    place o p (p v 2) (some v) = (v,false) ∧ place o p (p v 3) (some v) = (v,false) := by
  simp [place, (hp v).1.eq_iff]

omit [Fintype V] in
private theorem fixed_of_labels (hp : Orders g p) (o : V) (u : V × Bool → ZMod 2)
    (hu : ∀ e ∈ univ \ star g none, Binary.diff (splitAt g o p) u e = 0) :
    ∃ z, FixedPairs p z ∧ ∀ v, gapBit p z v = u (v,true) + u (v,false) := by
  let z (e : E) : ZMod 2 :=
    if (g e).1 = none then u (place o p e (g e).2) else u (place o p e (g e).1)
  have hz (v : V) (j : Fin 4) : z (p v j) = u (place o p (p v j) (some v)) := by
    let e := p v j
    have h : e ∈ star g (some v) := by
      rw [← (hp v).2]
      exact mem_image_of_mem _ (mem_univ _)
    have h' := (mem_filter.mp h).2
    change z e = u (place o p e (some v))
    by_cases ha : (g e).1 = some v
    · simp [z, ha]
    have hb : (g e).2 = some v := by simpa [ha] using h'
    by_cases ht : (g e).1 = none
    · simp [z, ht, hb]
    have he : e ∈ univ \ star g none := by simp [star, ht, hb]
    have hh := sub_eq_zero.mp (hu e he)
    simpa [z, ht, hb, splitAt] using hh
  refine ⟨z, fun v => ?_, fun v => ?_⟩
  · obtain ⟨a,b,c,d⟩ := places hp o v
    rw [hz, hz, hz, hz, a, b, c, d]
    exact ⟨rfl,rfl⟩
  · obtain ⟨a,_,c,_⟩ := places hp o v
    rw [gapBit, hz, hz, a, c]

omit [DecidableEq E] in
theorem star_identity (g : E → Option V × Option V) (f : E → Option V → ZMod 2) :
    (∑ e, (f e (g e).1 + f e (g e).2)) = ∑ v, ∑ e ∈ star g v, f e v := by
  simp only [star, sum_filter]
  rw [sum_comm (s := (univ : Finset (Option V)))]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : (g e).1 = (g e).2
  · simp [h, CharTwo.add_self_eq_zero]
  have hf : univ.filter (fun v => decide ((g e).1 = v) ≠ decide ((g e).2 = v)) =
      {(g e).1, (g e).2} := by
    ext v
    by_cases ha : (g e).1 = v
    · subst v
      simp [Ne.symm h]
    · simp [ha, Ne.symm ha, eq_comm]
  rw [← sum_filter, hf, sum_pair h]

/-- Use each label that is constant on the pairs.
A switch is possible if the sum of differences on the selected vertices is zero for each label. -/
theorem switch_of_orthogonal (hp : Orders g p) (hr : Ports g r) (d : V → ZMod 2)
    (hd : ∀ z, FixedPairs p z → (∑ v, d v * gapBit p z v) = 0) :
    ∃ y, Switch p r d y := by
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨0, fun _ => rfl, fun v => isEmptyElim v⟩
  | inr h =>
    obtain ⟨o⟩ := h
    have annihilate (u : V × Bool → ZMod 2)
        (hu : ∀ e ∈ univ \ star g none, Binary.diff (splitAt g o p) u e = 0) :
        ∑ a, d a.1 * u a = 0 := by
      obtain ⟨z,hz,hg⟩ := fixed_of_labels hp o u hu
      simpa [Fintype.sum_prod_type, Fintype.sum_bool, hg, mul_add] using hd z hz
    obtain ⟨y,hy,he⟩ := Uniform.marked_boundary (g := splitAt g o p)
      (star g none) (fun a => d a.1) annihilate
    refine ⟨y, fun i => hy _ (hr.2 ▸ mem_image_of_mem r (mem_univ i)), ?_⟩
    have hid (u : V × Bool → ZMod 2) :
        ∑ v, ((y (p v 0) + y (p v 1)) * u (v,true) +
          (y (p v 2) + y (p v 3)) * u (v,false)) =
        ∑ v, (d v * u (v,true) + d v * u (v,false)) := by
      let f (e : E) (a : Option V) := y e * u (place o p e a)
      have h0 : ∑ e ∈ star g none, f e none = 0 :=
        sum_eq_zero fun e hm => by simp [f, hy e hm]
      have h1 (v : V) : ∑ e ∈ star g (some v), f e (some v) =
          (y (p v 0) + y (p v 1)) * u (v,true) + (y (p v 2) + y (p v 3)) * u (v,false) := by
        obtain ⟨a,b,c,d'⟩ := places hp o v
        rw [← (hp v).2, sum_image (hp v).1.injOn, Fin.sum_univ_four]
        simp only [f, a,b,c,d', add_mul, add_assoc]
      have hh := star_identity g f
      rw [Fintype.sum_option, h0, zero_add] at hh
      simp_rw [h1] at hh
      rw [← hh]
      simpa [f, Binary.diff, splitAt, CharTwo.sub_eq_add, mul_add, Fintype.sum_prod_type,
        Fintype.sum_bool] using he u
    intro v
    constructor
    · simpa [Pi.single_apply] using hid (Pi.single (v,true) 1)
    · simpa [Pi.single_apply] using hid (Pi.single (v,false) 1)

#print axioms switch_of_orthogonal

end
end RailBridge.Paired

/-!
# Root constraints on switches

A fixed pair has the same label on its two edges.
If all pairs are fixed, the labels on the four root edges have even sum.
Two nonconstant root patterns then agree or have opposite colors.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}
    {z w : E → ZMod 2} {v : V}

def Quiet (p : V → Fin 4 → E) (r : Fin 4 → E) (z : E → ZMod 2) : Prop :=
  FixedPairs p z ∧ ∀ j, z (r j) = 0

def Locked (p : V → Fin 4 → E) (r : Fin 4 → E) (v : V) : Prop :=
  ∀ z, Quiet p r z → gapBit p z v = 0

theorem FixedPairs.root_sum (hp : Orders g p) (hr : Ports g r) (hz : FixedPairs p z) :
    ∑ i, z (r i) = 0 := by
  have h := star_identity g (fun e _ => z e)
  have h0 (v : V) : ∑ e ∈ star g (some v), z e = 0 := by
    rw [← (hp v).2, sum_image (hp v).1.injOn, Fin.sum_univ_four, (hz v).1,
      (hz v).2, CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero]
  rw [Fintype.sum_option, ← hr.2, sum_image hr.1.injOn] at h
  simpa [h0, CharTwo.add_self_eq_zero] using h.symm

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem FixedPairs.add (hz : FixedPairs p z) (hw : FixedPairs p w) : FixedPairs p (z + w) :=
  fun i => by simp [Pi.add_apply, (hz i).1, (hz i).2, (hw i).1, (hw i).2]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem gapBit_add (z w : E → ZMod 2) (v : V) :
    gapBit p (z+w) v = gapBit p z v + gapBit p w v := by
  simp only [gapBit, Pi.add_apply, add_add_add_comm]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Locked.zero_of_const (hv : Locked p r v) (hz : FixedPairs p z)
    (hc : ∀ j, z (r j) = z (r 0)) : gapBit p z v = 0 := by
  let w : E → ZMod 2 := fun _ => z (r 0)
  have h : Quiet p r (z + w) := ⟨hz.add (fun _ => ⟨rfl,rfl⟩), fun j => by
    rw [Pi.add_apply, hc]
    exact CharTwo.add_self_eq_zero _⟩
  have h' := hv _ h
  have hg : gapBit p w v = 0 := CharTwo.add_self_eq_zero _
  rwa [gapBit_add, hg, add_zero] at h'

private theorem root_binary (a b : Fin 4 → ZMod 2) (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (hc : ∑ i, a i * b i = 0) :
    (∀ i, a i = a 0) ∨ (∀ i, b i = b 0) ∨ (∀ i, a i + b i = a 0 + b 0) := by
  have hv : ∀ a b c d e f g h : ZMod 2,
      a + b + c + d = 0 → e + f + g + h = 0 → a*e + b*f + c*g + d*h = 0 →
      (b = a ∧ c = a ∧ d = a) ∨ (f = e ∧ g = e ∧ h = e) ∨
        (b+f = a+e ∧ c+g = a+e ∧ d+h = a+e) := by decide
  simp only [Fin.sum_univ_four] at ha hb hc
  rcases hv _ _ _ _ _ _ _ _ ha hb hc with h | h | h
  · exact .inl (fun i => by fin_cases i <;> first | rfl | exact h.1 | exact h.2.1 | exact h.2.2)
  · exact .inr (.inl (fun i => by fin_cases i <;> first | rfl | exact h.1 | exact h.2.1 | exact h.2.2))
  · exact .inr (.inr (fun i => by fin_cases i <;> first | rfl | exact h.1 | exact h.2.1 | exact h.2.2))

theorem Locked.same_gap (hp : Orders g p) (hr : Ports g r) (hv : Locked p r v)
    (hz : FixedPairs p z) (hw : FixedPairs p w)
    (hn : ¬ ∀ j, z (r j) = z (r 0)) (hm : ¬ ∀ j, w (r j) = w (r 0)) :
    gapBit p z v = gapBit p w v := by
  have hm' : FixedPairs p (z*w) := fun i => by
    simp [Pi.mul_apply, (hz i).1, (hz i).2, (hw i).1, (hw i).2]
  have hh := root_binary (z ∘ r) (w ∘ r) (hz.root_sum (g := g) hp hr) (hw.root_sum (g := g) hp hr)
    (hm'.root_sum (g := g) hp hr)
  have h := hv.zero_of_const (hz.add hw) ((hh.resolve_left hn).resolve_left hm)
  rwa [gapBit_add, ← CharTwo.sub_eq_add, sub_eq_zero] at h

/-- If a single switch fails, a test vector has different labels at that vertex. -/
theorem fixed_gap_of_no_switch (hp : Orders g p) (hr : Ports g r)
    (hs : ¬ ∃ y, Switch p r (Pi.single v 1) y) :
    ∃ z, FixedPairs p z ∧ gapBit p z v = 1 := by
  by_contra! hn
  apply hs
  refine switch_of_orthogonal hp hr _ (fun z hz => ?_)
  have h : gapBit p z v = 0 := by
    have h1 := hn z hz
    generalize gapBit p z v = a at *
    fin_cases a <;> first | rfl | exact (h1 rfl).elim
  simp [Pi.single_apply, h]

/-- At a locked vertex, failure of the single switch forces the same difference
for each nonconstant root pattern. -/
theorem Locked.gap_one (hp : Orders g p) (hr : Ports g r)
    (hv : Locked p r v) (hs : ¬ ∃ y, Switch p r (Pi.single v 1) y)
    (hz : FixedPairs p z) (hn : ¬ ∀ j, z (r j) = z (r 0)) :
    gapBit p z v = 1 := by
  obtain ⟨w,hw,he⟩ := fixed_gap_of_no_switch hp hr hs
  have h : ¬ ∀ j, w (r j) = w (r 0) := fun h =>
    zero_ne_one ((hv.zero_of_const hw h).symm.trans he)
  exact (hv.same_gap hp hr hz hw hn h).trans he

/-- If two locked vertices have no single switch, a joint switch is possible. -/
theorem switch_two (hp : Orders g p) (hr : Ports g r)
    {a b : V} (ha : Locked p r a) (hb : Locked p r b)
    (hsa : ¬ ∃ y, Switch p r (Pi.single a 1) y)
    (hsb : ¬ ∃ y, Switch p r (Pi.single b 1) y) :
    ∃ y, Switch p r (Pi.single a 1 + Pi.single b 1) y := by
  apply switch_of_orthogonal hp hr
  intro z hz
  have h : gapBit p z a = gapBit p z b := by
    by_cases hn : ∀ j, z (r j) = z (r 0)
    · rw [ha.zero_of_const hz hn, hb.zero_of_const hz hn]
    · rw [ha.gap_one hp hr hsa hz hn, hb.gap_one hp hr hsb hz hn]
  simp [Pi.single_apply, add_mul, sum_add_distrib, h, CharTwo.add_self_eq_zero]

#print axioms switch_two

end
end RailBridge.Paired
