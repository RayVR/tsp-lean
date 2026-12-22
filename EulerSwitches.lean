import RainbowTrails
import EulerColumns
import FlowOverlap

/-!
# Independent colors from one Euler circuit

Split the circuit at the two visits to the root.
The second bit records the two parts.
The first bit can change at a subset of vertices that the parts share.
-/

namespace RailBridge.Chords
open Finset Binary Paired
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {R : Equiv.Perm (V × Bool)}
    {U : V → V × Bool → ZMod 2} {s t : V} {D : Finset V}

omit [DecidableEq V] in
private theorem edge_sum (w : V × Bool → ZMod 2) (f : V → ZMod 2) :
    ∑ p, w (R p) * diff (edge R) f p =
    ∑ v : V, ((w (R (v,false)) - w (v,false)) +
      (w (R (v,true)) - w (v,true))) * f v := by
  simp only [Binary.diff, edge, mul_sub]
  rw [sum_sub_distrib, Equiv.sum_comp R (fun p => w p * f p.1), ← sum_sub_distrib,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  simp only [Fintype.sum_bool, add_mul, sub_mul, add_comm]

omit [DecidableEq V] in
private theorem edge_flow {w : V × Bool → ZMod 2} {d : V → ZMod 2}
    (hw : ∀ p, w (R p) - w p = d p.1) :
    Flow (edge R) (fun p => w (R p)) := by
  intro f
  rw [edge_sum]
  simp only [hw, CharTwo.add_self_eq_zero, zero_mul, sum_const_zero]

/-- The common boundary contains only the root and all selected vertices. -/
private theorem edge_overlap (hU : Columns R U)
    (hs : s ∉ D) (hod : ∑ v ∈ D, entry U s v = 1)
    (hd : ∀ v ∈ D, entry U v s = 1) :
    overlap (edge R) (fun p => code U D (R p)) (fun p => U s (R p)) =
      fun v => if v ∈ insert s D then 1 else 0 := by
  funext v
  unfold overlap
  rw [← star_value]
  change (∑ p, (code U D (R p) * U s (R p)) *
      diff (edge R) (fun w => if w = v then 1 else 0) p) = _
  rw [edge_sum (w := fun p => code U D p * U s p)]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  have hstep (p) : code U D (R p) = (if p.1 ∈ D then 1 else 0) + code U D p :=
    eq_add_of_sub_eq (code_step hU D p)
  have hbit (p) : U s (R p) = (if p.1 = s then 1 else 0) + U s p :=
    eq_add_of_sub_eq (hU s p)
  simp only [hstep,hbit]
  by_cases hv : v = s
  · subst v
    have hs' : code U D (s,false) - code U D (s,true) = 1 := by
      rw [code,code,← sum_sub_distrib]
      exact hod
    simp [hs, mul_add, CharTwo.sub_eq_add, add_assoc, CharTwo.add_self_eq_zero] at hs' ⊢
    exact hs'
  by_cases hv' : v ∈ D
  · have hp := hd v hv'
    simp [entry, CharTwo.sub_eq_add] at hp
    simp [hv,hv',add_mul, CharTwo.sub_eq_add, add_assoc, CharTwo.add_self_eq_zero, hp]
  simp [hv,hv']

/-- On each part the trail label follows the initial circuit. -/
private theorem edge_trail (hR : Single R) (hU : Columns R U) (b : ZMod 2)
    (u : ZMod 2 → V → ZMod 2)
    (hu : OnTrail (edge R) (fun p => code U D (R p)) (fun p => U s (R p))
      (fun v => if v ∈ insert s D then 1 else 0) b u) :
    ∀ a v, (∃ p ∈ Paired.star (edge R) v, code U D (R p) = a ∧ U s (R p) = b) →
      u a v = u 0 s := by
  have hv (v) (h : v ∈ insert s D) (a : ZMod 2) : u a v = u 0 v := by
    have h' := hu.2 v (by simp [h])
    fin_cases a
    · rfl
    exact h'.symm
  let f (p : V × Bool) := if U s p = b then u (code U D p) p.1 else u 0 s
  have same (p) : f (R p) - f p = 0 := by
    have h : f (R p) = if U s (R p) = b then u (code U D (R p)) p.1 else u 0 s := by
      unfold f
      split
      · rename_i h
        exact (sub_eq_zero.mp (hu.1 _ p rfl h)).symm
      rfl
    rw [h]
    by_cases hp : p.1 = s
    · simp [f,hp,hv s (mem_insert_self s D)]
    have hy : U s (R p) = U s p := sub_eq_zero.mp (by rw [hU s p,if_neg hp])
    by_cases hm : p.1 ∈ D
    · simp [f,hy,hv p.1 (mem_insert_of_mem hm)]
    have hx : code U D (R p) = code U D p := sub_eq_zero.mp (by rw [code_step hU,if_neg hm])
    simp [f,hy,hx]
  rintro a v ⟨p,hp,rfl,hb⟩
  have hc := hR.constant f same (R p) (s,false)
  simp [f,hb,hv s (mem_insert_self s D)] at hc
  have hp' : p.1 = v ∨ (R p).1 = v := by
    by_contra! hn
    simp [Paired.star,edge,hn.1,hn.2] at hp
  rcases hp' with rfl|rfl
  · exact (sub_eq_zero.mp (hu.1 _ p rfl hb)).trans hc
  exact hc

variable {E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}
    {i : (V × Bool) ≃ E}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem tour_diff
    (hi : ∀ p, g (i p) = edge R p ∨ g (i p) = (edge R p).swap)
    (f : V → ZMod 2) (p) :
    Binary.diff g f (i p) = Binary.diff (edge R) f p := by
  rcases hi p with h|h
  · rw [Binary.diff, h, Binary.diff]
  simp [Binary.diff,h,CharTwo.sub_eq_add,add_comm]

omit [DecidableEq V] [DecidableEq E] in
private theorem tour_flow (hi : ∀ p, g (i p) = edge R p ∨ g (i p) = (edge R p).swap)
    {w : V × Bool → ZMod 2} (hw : Flow (edge R) w) :
    Flow g (fun e => w (i.symm e)) := by
  intro f
  rw [← Equiv.sum_comp i]
  simpa only [i.symm_apply_apply, tour_diff hi] using hw f

/-- A binary linear system on one Euler circuit suffices for all three independent rows.
The first bit changes at the two visits to each vertex of `D`.
The second bit changes only at `s`. -/
theorem Single.independent_switches (hR : Single R) (hU : Columns R U)
    (hg : Quartic g) (hi : ∀ p, g (i p) = edge R p ∨ g (i p) = (edge R p).swap)
    {A B : V → E}
    (hs : s ∉ D) (ht : t ≠ s) (htd : t ∉ D)
    (hod : ∑ v ∈ D, entry U s v = 1) (hd : ∀ v ∈ D, entry U v s = 1)
    (hm : ∀ v, A v ∈ Paired.star g v ∧ B v ∈ Paired.star g v ∧
      (U s (R (i.symm (A v))) = U s (R (i.symm (B v))) →
        code U D (R (i.symm (A v))) - code U D (R (i.symm (B v))) = 1)) :
    IndependentTriple g s t A B (fun j e => decide (triple
      (fun f => code U D (R (i.symm f))) (fun f => U s (R (i.symm f))) j e = 1)) := by
  have hy := tour_flow hi
    (edge_flow (R := R) (w := U s) (d := fun v => if v = s then 1 else 0) (hU s))
  have hx := tour_flow hi (edge_flow (R := R) (w := code U D)
    (d := fun v => if v ∈ D then 1 else 0) (code_step hU D))
  have ho : overlap g (fun e => code U D (R (i.symm e))) (fun e => U s (R (i.symm e))) =
      fun v => if v ∈ insert s D then 1 else 0 := by
    rw [← edge_overlap hU hs hod hd]
    funext v
    unfold overlap
    rw [← star_value,← star_value,← Equiv.sum_comp i]
    simp only [i.symm_apply_apply,tour_diff hi]
  have hr := hy.realizes_overlap (x := fun e => code U D (R (i.symm e)))
  rw [ho] at hr
  refine hr.independent_on_trails hg hx ?_ (by simp) (by simp [ht,htd]) ?_
  · intro v
    refine ⟨(hm v).1,(hm v).2.1,or_iff_not_imp_right.mpr ?_⟩
    intro h k
    have e := (hm v).2.2 (not_not.mp h)
    rw [k,sub_self] at e
    exact zero_ne_one e
  intro b u hu a v hv
  apply edge_trail (D := D) (s := s) hR hU b u _ a v
  · obtain ⟨e,hv,ha,hb⟩ := hv
    refine ⟨i.symm e,?_,ha,hb⟩
    rcases hi (i.symm e) with h|h
    · rw [i.apply_symm_apply] at h
      simpa [Paired.star,h] using hv
    rw [i.apply_symm_apply] at h
    simpa [Paired.star,h,iff_comm] using hv
  refine ⟨?_,hu.2⟩
  intro c p hc hp
  rw [← tour_diff hi]
  apply hu.1 c (i p) <;> simp [hc,hp]

#print axioms Single.independent_switches
end
end RailBridge.Chords
