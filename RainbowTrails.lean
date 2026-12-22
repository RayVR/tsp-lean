import RainbowLabels

/-!
# Two trails along the first cycles

A trail can change its first bit only at a mark.
The parity matrix for this one pair of trail partitions suffices.
If each second color has one trail, the overlap also connects the first cycles.
-/

namespace RailBridge.Binary
open Finset Paired
noncomputable section

variable {V E : Type} {g : E → V × V} {x y : E → ZMod 2} {z : V → ZMod 2}

/-- A trail label follows the first factor at each unmarked vertex.
The two values agree at each mark. -/
def OnTrail (g : E → V × V) (x y : E → ZMod 2) (z : V → ZMod 2)
    (b : ZMod 2) (u : ZMod 2 → V → ZMod 2) : Prop :=
  (∀ a e, x e = a → y e = b → diff g (u a) e = 0) ∧
  ∀ v, z v = 1 → u 0 v = u 1 v

/-- A label that agrees along one bit pair is orthogonal to the trail of its second bit. -/
private theorem RealizesMarks.trail_zero [Fintype V] [Fintype E]
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ)
    {b : ZMod 2} {w : ZMod 2 → V → ZMod 2} (hw : OnTrail g x y z b w)
    (a : ZMod 2) (f : V → ZMod 2) (hf : ∀ e, x e = a → y e = b → diff g f e = 0) :
    ∑ v, z v * (f v * w 0 v) = 0 := by
  have hp := hr.symbol_sum hx he a b (fun v => f v * w a v) (by
    intro e ha hb
    simp [diff,sub_eq_zero.mp (hf e ha hb),sub_eq_zero.mp (hw.1 a e ha hb)])
  refine Eq.trans (sum_congr rfl ?_) hp
  intro v _
  rcases (show ∀ p : ZMod 2, p = 0 ∨ p = 1 by decide) (z v) with h|h
  · simp [h]
  fin_cases a
  · rfl
  exact congrArg (fun t => z v * (f v * t)) (hw.2 v h)

/-- One parity matrix on the trails of the second row suffices.
Only the restrictions of labels to the marks enter its two kernels. -/
theorem RealizesMarks.rainbow_of_trails [Fintype V] [Fintype E]
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ)
    {s : V} (hs : z s = 1)
    (hd : ∀ b u, OnTrail g x y z b u →
      (∀ w, OnTrail g x y z (1+b) w → ∑ v, z v * (u 0 v * w 0 v) = 0) →
      ∀ v, z v = 1 → u 0 v = u 0 s) :
    RainbowTest g (fun i e => decide (triple x y i e = 1)) z := by
  intro L hL ht
  let D (i : Fin 3) (a : ZMod 2) (v : V) := L (i,decide (a = 1)) v - L (i,decide (a = 1)) s
  have hp (i : Fin 3) (a : ZMod 2) : OnParts g (triple x y i) a (D i a) := by
    intro e ha
    have h := hL (i,decide (a = 1)) e (mem_filter.mpr ⟨mem_univ _,by simp [ha]⟩)
    simp [D,diff,h]
  have hsD (i : Fin 3) (a : ZMod 2) : D i a s = 0 := sub_self _
  have eq (v : V) (hv : z v = 1) :
      D 1 0 v + D 1 1 v = D 0 0 v + D 0 1 v + D 2 0 v + D 2 1 v := by
    have h := ht v s hv hs
    simp only [Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool] at h
    rw [← sub_eq_zero, CharTwo.sub_eq_add]
    simp [D]
    linear_combination h
  have hy (b : ZMod 2) (v : V) (hv : z v = 1) : D 1 b v = 0 := by
    rw [← hsD 1 b]
    refine hd b (fun _ => D 1 b) ⟨fun _ e _ hb => hp 1 b e hb,fun _ _ => rfl⟩ ?_ v hv
    intro w hw
    have hX (a : ZMod 2) := hr.trail_zero hx he hw a (D 0 a) (fun e ha _ => hp 0 a e ha)
    have hY := hr.trail_zero hx he hw 0 (D 1 (1+b)) (fun e _ hb => hp 1 (1+b) e hb)
    have hZ (a : ZMod 2) := hr.trail_zero hx he hw (a + (1+b)) (D 2 a) (by
      intro e ha hb
      apply hp 2 a
      change x e + y e = a
      rw [ha,hb,add_assoc,CharTwo.add_self_eq_zero,add_zero])
    calc
      _ = ∑ u, z u * ((D 1 (1+b) u + (D 0 0 u + D 0 1 u + D 2 0 u + D 2 1 u)) * w 0 u) := by
        apply sum_congr rfl
        intro u _
        rcases (show ∀ p : ZMod 2, p = 0 ∨ p = 1 by decide) (z u) with h|h
        · simp [h]
        rw [← eq u h]
        have hb : D 1 b u = D 1 (1+b) u + (D 1 0 u + D 1 1 u) := by
          rcases (show ∀ p : ZMod 2, p = 0 ∨ p = 1 by decide) b with e|e
          · rw [e,add_zero,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
          · rw [e,CharTwo.add_self_eq_zero,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
        rw [← hb]
      _ = 0 := by simp only [add_mul,mul_add,sum_add_distrib,hX,hY,hZ,add_zero]
  have hpair (b : ZMod 2) (v : V) (hv : z v = 1) : D 0 0 v + D 2 b v = 0 := by
    let p (a : ZMod 2) (u : V) := D 0 a u + D 2 (a+b) u
    have hps : p 0 s = 0 := by simp [p,hsD]
    have hpT : OnTrail g x y z b p := by
      constructor
      · intro a e ha hb
        have hz : triple x y 2 e = a + b := by
          change x e + y e = a+b
          rw [ha,hb]
        simp [diff,p,sub_eq_zero.mp (hp 0 a e ha),sub_eq_zero.mp (hp 2 (a+b) e hz)]
      · intro u hu
        have h := eq u hu
        rw [hy 0 u hu,hy 1 u hu,add_zero] at h
        dsimp [p]
        rw [zero_add,← sub_eq_zero,CharTwo.sub_eq_add]
        refine Eq.trans ?_ h.symm
        rcases (show ∀ p : ZMod 2, p = 0 ∨ p = 1 by decide) b with e|e
        · rw [e,add_zero]
          ring
        · rw [e,CharTwo.add_self_eq_zero]
          ring
    have hpk (w) (hw : OnTrail g x y z (1+b) w) :
        ∑ u, z u * (p 0 u * w 0 u) = 0 := by
      have hX := hr.trail_zero hx he hw 0 (D 0 0) (fun e ha _ => hp 0 0 e ha)
      have hZ := hr.trail_zero hx he hw 1 (D 2 b) (by
        intro e ha hb
        apply hp 2 b
        change x e + y e = b
        rw [ha,hb,← add_assoc,CharTwo.add_self_eq_zero,zero_add])
      simp only [p,zero_add,add_mul,mul_add,sum_add_distrib,hX,hZ,add_zero]
    simpa only [p,zero_add] using (hd b p hpT hpk v hv).trans hps
  have hXeq (v : V) (hv : z v = 1) : D 0 0 v = D 0 1 v := by
    have h := eq v hv
    rw [hy 0 v hv,hy 1 v hv,add_zero] at h
    have hz : D 2 0 v = D 2 1 v :=
      add_left_cancel ((hpair 0 v hv).trans (hpair 1 v hv).symm)
    rw [hz,add_assoc,CharTwo.add_self_eq_zero,add_zero] at h
    rw [← sub_eq_zero,CharTwo.sub_eq_add]
    exact h.symm
  have hX (v : V) (hv : z v = 1) : D 0 0 v = 0 := by
    refine Eq.trans ?_ (hsD 0 0)
    refine hd 0 (D 0) ⟨fun a e ha _ => hp 0 a e ha,hXeq⟩ ?_ v hv
    exact fun w hw => hr.trail_zero hx he hw 0 (D 0 0) (fun e ha _ => hp 0 0 e ha)
  have hall (i : Fin 3) (a : ZMod 2) (v : V) (hv : z v = 1) : D i a v = 0 := by
    fin_cases i
    · rcases (show ∀ p : ZMod 2, p = 0 ∨ p = 1 by decide) a with e|e
      · exact e.symm ▸ hX v hv
      · exact e.symm ▸ (hXeq v hv).symm.trans (hX v hv)
    · exact hy a v hv
    · simpa [hX v hv] using hpair a v hv
  rintro ⟨i,c⟩ u v hu hv
  have h (a : ZMod 2) :=
    (sub_eq_zero.mp (hall i a u hu)).trans (sub_eq_zero.mp (hall i a v hv)).symm
  cases c
  · exact h 0
  · exact h 1

#print axioms RealizesMarks.rainbow_of_trails

/-- If each second color gives one trail, the overlap connects the first cycles.
The two trails also give the label test on that overlap. -/
theorem RealizesMarks.two_trails [Fintype V] [DecidableEq V] [Fintype E]
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ)
    {s : V} (hs : z s = 1)
    (hdeg : ∀ v a, ((Paired.star g v).filter fun e => x e = a).card = 2)
    (ht : ∀ b u, OnTrail g x y z b u → ∀ a v,
      (∃ e ∈ Paired.star g v, x e = a ∧ y e = b) → u a v = u 0 s) :
    Connected (incidence g x) (univ.filter fun v => z v = 1) ∧
    RainbowTest g (fun i e => decide (triple x y i e = 1)) z := by
  have exists_edge (v a) : ∃ e ∈ Paired.star g v, x e = a := by
    obtain ⟨e,he'⟩ := card_pos.mp ((show 0 < 2 by decide).trans_eq (hdeg v a).symm)
    exact ⟨e,mem_filter.mp he'⟩
  constructor
  · intro f hf
    let d (a : ZMod 2) (v : V) :=
      if a = 0 then (incidence g x v).1 else (incidence g x v).2
    let encode (q : Bool) : ZMod 2 := if q then 1 else 0
    let u (a : ZMod 2) (v : V) := encode (f (d a v))
    have hu (b) : OnTrail g x y z b u := by
      constructor
      · intro a e ha _
        apply sub_eq_zero.mpr
        rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with h|h
        · simpa [u,d,h] using congrArg encode ((incidence_parts f e).1 (ha.trans h))
        · simpa [u,d,h] using congrArg encode ((incidence_parts f e).2 (ha.trans h))
      intro v hv
      simp [u,d,hf v (mem_filter.mpr ⟨mem_univ _,hv⟩)]
    have hf' (i) : encode (f i) = u 0 s := by
      obtain ⟨v,hi⟩ := incidence_cover (g := g) (x := x) i
      obtain ⟨a,ha⟩ : ∃ a, i = d a v := by
        rcases hi with h|h
        · exact ⟨0,by simp [d,h]⟩
        · exact ⟨1,by simp [d,h]⟩
      obtain ⟨e,hv,hx'⟩ := exists_edge v a
      rw [ha]
      exact ht (y e) u (hu _) a v ⟨e,hv,hx',rfl⟩
    have hinj : Function.Injective encode := by
      intro i j
      cases i <;> cases j <;> simp [encode]
    exact fun i j => hinj ((hf' i).trans (hf' j).symm)
  apply hr.rainbow_of_trails hx he hs
  intro b u hu _ v hv
  apply ht b u hu 0 v
  by_contra! hn
  have h := hr.star 0 v
  have hzero : (∑ e ∈ Paired.star g v, if x e = 0 then y e else 0) = 0 := by
    calc
      _ = ∑ e ∈ (Paired.star g v).filter (fun e => x e = 0), (1+b) := by
        rw [sum_filter]
        refine sum_congr rfl fun e hmem => ?_
        by_cases hxe : x e = 0
        · rw [if_pos hxe, if_pos hxe]
          exact (show ∀ p q : ZMod 2, p ≠ q → p = 1+q by decide) _ _ (hn e hmem hxe)
        simp [hxe]
      _ = 0 := by rw [sum_const,hdeg,two_smul,CharTwo.add_self_eq_zero]
  exact zero_ne_one (hzero.symm.trans (h.trans hv))

#print axioms RealizesMarks.two_trails

end
end RailBridge.Binary
