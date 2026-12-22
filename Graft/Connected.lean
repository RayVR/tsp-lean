import Graft.Frame

/-!
# A connection on each side

One edge from each outward slot connects an arm.
The even degrees and one crossing contact on each arm then connect the two arms.
-/

namespace Graft.Layout
open Finset Spine RailBridge
open scoped Classical
noncomputable section

variable {I E : Type} [LinearOrder I] {D : Layout I E} {s : Bool} {X : Finset E}

theorem Pick.slot_unique (h : D.Pick s X) {i : I} (hi : D.side i = s) (t : Bool) :
    ∃! e, e ∈ X ∧ D.slot i t e := by
  obtain ⟨e,he⟩ := card_eq_one.mp (h.one i hi t)
  have hm : ∃! d, d ∈ X.filter (D.slot i t) := by rw [he]; simp
  simpa only [mem_filter] using hm

theorem Pick.incidence (h : D.Pick s X) {i : I} (hi : D.side i = s) :
    (X.filter (D.inc i)).card = 2 := by
  by_cases hl : D.last i
  · have he (t) : D.port (i,t) = D.slot i t := by funext; simp [slot,hl]
    rw [port_count,he,he,h.one i hi,h.one i hi]
  have hU : X.filter (D.inc i) = X.filter (D.slot i false) ∪ X.filter (D.slot i true) := by
    ext e
    simp [slot,hl,inc,out]
    tauto
  have hd : Disjoint (X.filter (D.slot i false)) (X.filter (D.slot i true)) := by
    rw [disjoint_left]
    intro e ha hb
    simp [slot,hl] at ha hb
    exact ha.2.2 hb.2
  rw [hU,card_union_of_disjoint hd,h.one i hi,h.one i hi]

def test (D : Layout I E) (f : I × Bool → ZMod 2) (e : E) :=
  f (D.a e) + f (D.b e)

def mark (i : I) (j : I) : ZMod 2 := if i = j then 1 else 0

theorem test_mark (D : Layout I E) (i : I) (e : E) :
    D.test (onBlocks (mark i)) e = if D.inc i e then 1 else 0 := by
  have ht := (D.lt e).ne
  by_cases ha : (D.a e).1 = i
  · have hb : (D.b e).1 ≠ i := fun h => ht (ha.trans h.symm)
    simp [test,onBlocks,mark,inc,ha,Ne.symm hb]
  by_cases hb : (D.b e).1 = i
  · simp [test,onBlocks,mark,inc,hb,Ne.symm ha]
  · simp [test,onBlocks,mark,inc,ha,hb,Ne.symm ha,Ne.symm hb]

lemma Pick.even_at (h : D.Pick s X) {i : I} (hi : D.side i = s) :
    ∑ e ∈ X, D.test (onBlocks (mark i)) e = 0 := by
  simp_rw [test_mark]
  rw [← sum_filter,sum_const,h.incidence hi]
  decide

variable [Fintype I]

theorem expand_blocks (D : Layout I E) (X : Finset E) (f : I → ZMod 2) :
    ∑ e ∈ X, D.test (onBlocks f) e =
      ∑ i, (∑ e ∈ X, D.test (onBlocks (mark i)) e) * f i := by
  simp only [sum_mul]
  rw [sum_comm (s := univ) (t := X)]
  exact sum_congr rfl fun e _ => by
    simp [test,onBlocks,mark,add_mul,sum_add_distrib,ite_mul]

theorem Pick.even_on (h : D.Pick s X) (f : I → ZMod 2)
    (hf : ∀ i, D.side i ≠ s → f i = 0) :
    ∑ e ∈ X, D.test (onBlocks f) e = 0 := by
  rw [expand_blocks]
  exact sum_eq_zero fun i _ => by
    by_cases hi : D.side i = s
    · rw [h.even_at hi,zero_mul]
    · rw [hf i hi,mul_zero]

/-- The second choice permutes only the outward contacts on each arm. -/
structure Along (D : Layout I E) (P : Equiv.Perm E) : Prop where
  fixed : ∀ e, ¬ D.same (D.a e).1 (D.b e).1 → P e = e
  moves : ∀ i e, D.out i e → D.out i (P e)

variable {P : Equiv.Perm E}

omit [Fintype I] in
theorem Along.first (h : D.Along P) (e : E) : (D.a (P e)).1 = (D.a e).1 := by
  by_cases he : D.same (D.a e).1 (D.b e).1
  · exact (h.moves _ _ ⟨rfl,he⟩).1
  rw [h.fixed _ he]

omit [Fintype I] in
theorem Along.second (h : D.Along P) (e : E) : D.same (D.b (P e)).1 (D.b e).1 := by
  by_cases he : D.same (D.a e).1 (D.b e).1
  · have hm := (h.moves _ _ ⟨rfl,he⟩).2
    exact ⟨hm.1.symm.trans he.1,hm.2.symm.trans he.2⟩
  simp [h.fixed _ he,same]

private lemma Pick.bridge (h : D.Pick s X) :
    ∃ e ∈ X, D.inside s e ∧ D.arm (D.a e).1 ≠ D.arm (D.b e).1 := by
  by_contra! hn
  let g (k : I) : ZMod 2 := if D.side k = s ∧ D.arm k = true then 1 else 0
  have hz := h.even_on g (fun k hk => by simp [g,hk])
  have he : ∑ e ∈ X, D.test (onBlocks g) e =
      ∑ e ∈ X, if D.across s true e then 1 else 0 := by
    apply sum_congr rfl
    intro e hx
    have hv := h.valid e hx
    by_cases ha : D.side (D.a e).1 = s <;> by_cases hb : D.side (D.b e).1 = s
    · have hr := hn _ hx ⟨ha,hb⟩
      have hd : ∀ z : ZMod 2, z + z = 0 := by decide
      simp [test,onBlocks,g,across,ha,hb,hr,hd]
    · simp [test,onBlocks,g,across,ha,hb]
    · simp [test,onBlocks,g,across,ha,hb]
    · exact (hv.elim ha hb).elim
  rw [he,← sum_filter,sum_const,h.cross] at hz
  exact absurd hz (by decide)

private lemma Pick.arm_const (h : D.Pick s X) (p : D.Along P) (f : I → Bool)
    (hf : ∀ e ∈ X, D.inside s e →
      f (D.a e).1 = f (D.b e).1 ∨ f (D.a (P e)).1 = f (D.b (P e)).1)
    {i j : I} (hi : D.side i = s) (he : D.same i j) : f i = f j := by
  let A := univ.filter fun k => D.same i k
  have hm (k : I) : k ∈ A ↔ D.same i k := by simp [A]
  have hm0 := (hm i).mpr (by simp [same])
  have hA : A.Nonempty := ⟨_,hm0⟩
  let z := A.max' hA
  have hz := (hm z).mp (max'_mem A hA)
  have ha (u) (hu : u ∈ A) : f u = f z := by
    by_contra hu'
    let R := A.filter fun v => f v ≠ f z
    have hR : R.Nonempty := ⟨u,mem_filter.mpr ⟨hu,hu'⟩⟩
    let v := R.max' hR
    obtain ⟨hv,hn⟩ := mem_filter.mp (show v ∈ R from max'_mem R hR)
    have hd := (hm v).mp hv
    have hvz : v < z := lt_of_le_of_ne (le_max' A v hv)
      (fun eq => hn (congrArg f eq))
    have hlast : ¬ D.last v := fun h' =>
      h' ⟨z,⟨hd.1.symm.trans hz.1,hd.2.symm.trans hz.2⟩,hvz⟩
    have hvside := hd.1.symm.trans hi
    obtain ⟨e,⟨hx,hs⟩,_⟩ := h.slot_unique hvside true
    have ho : D.out v e := by simpa [slot,hlast] using hs
    have bad (d) (hd' : D.out v d) (heq : f (D.a d).1 = f (D.b d).1) : False := by
      have hb := D.lt d
      rw [hd'.1] at hb heq
      apply not_lt_of_ge (le_max' R (D.b d).1 ?_) hb
      exact mem_filter.mpr ⟨(hm _).mpr ⟨hd.1.trans hd'.2.1,hd.2.trans hd'.2.2⟩,
        fun eq => hn (heq.trans eq)⟩
    exact (hf e hx ⟨by rw [ho.1,hvside],ho.2.1.symm.trans hvside⟩).elim
      (bad e ho) (bad (P e) (p.moves _ e ho))
  exact (ha i hm0).trans (ha j ((hm j).mpr he)).symm

/-- Each choice of a primary or secondary edge at each internal position connects the side. -/
theorem Pick.connected (h : D.Pick s X) (p : D.Along P) (f : I → Bool)
    (hf : ∀ e ∈ X, D.inside s e →
      f (D.a e).1 = f (D.b e).1 ∨ f (D.a (P e)).1 = f (D.b (P e)).1)
    (i j : I) (hi : D.side i = s) (hj : D.side j = s) : f i = f j := by
  obtain ⟨e,hx,he,ha⟩ := h.bridge
  have hlink : f (D.a e).1 = f (D.b e).1 := by
    have hd : ¬ D.same (D.a e).1 (D.b e).1 := fun h => ha h.2
    simpa [p.fixed _ hd] using hf _ hx he
  have hall (v) (hv : D.side v = s) : f v = f (D.a e).1 := by
    by_cases har : D.arm v = D.arm (D.a e).1
    · exact h.arm_const p f hf hv ⟨hv.trans he.1.symm,har⟩
    have hb : D.arm v = D.arm (D.b e).1 := by
      revert ha har
      cases D.arm v <;> cases D.arm (D.a e).1 <;> cases D.arm (D.b e).1 <;> decide
    exact (h.arm_const p f hf hv ⟨hv.trans he.2.symm,hb⟩).trans hlink.symm
  exact (hall i hi).trans (hall j hj).symm

end
end Graft.Layout
