import TwistTree
import SquareCapCuts

/-!
# Four edges across each cut of the rail labels

A change on one rotation forces changes at two different squares.
For a cut constant on each rotation, use two connected sets.
The second set avoids one edge that crosses the cut in the first set.
-/

namespace RailBridge

open Finset RailMixture

noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V]
    (d : V × Bool → I) (a : Equiv.Perm (V × Bool))
    (ha : ∀ i j, a.SameCycle i j ↔ d i = d j)
    (hl : ∀ v, d (v,false) ≠ d (v,true))

omit [DecidableEq V] [Fintype V] in
include hl in
private theorem mark_eq {p q : V × Bool} (hp : p.1 = q.1) (he : d p = d q) : p = q := by
  obtain ⟨v,j⟩ := p
  obtain ⟨u,b⟩ := q
  change v = u at hp
  subst u
  cases j <;> cases b <;> first | rfl | exact (hl v he).elim | exact (hl v he.symm).elim

omit [DecidableEq V] in
include ha hl in
private theorem two_steps (f : V × Bool → Bool)
    (h : ∃ p, f p ≠ f (a p)) :
    ∃ p q, p.1 ≠ q.1 ∧ f (a p) ≠ f (a (a p)) ∧ f (a q) ≠ f (a (a q)) := by
  classical
  obtain ⟨u,hu⟩ := h
  have he (p) : d (a p) = d p := (ha _ _).mp (Equiv.Perm.SameCycle.rfl.apply_left)
  let y := fun p => if d p = d u then f (a p) else false
  have he' : d (a.symm u) = d u := by simpa using (he (a.symm u)).symm
  have ht := transition_two a y ⟨a.symm u,by simpa [y,he,he'] using hu⟩
  rw [sum_boole] at ht
  have hb : 2 ≤ (univ.filter fun p => y p ≠ y (a p)).card := by exact_mod_cast ht
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hb
  have hx (x) (h : y x ≠ y (a x)) :
      d x = d u ∧ f (a x) ≠ f (a (a x)) := by
    by_cases hd : d x = d u <;> simp [y,he,hd] at h ⊢
    exact h
  obtain ⟨hdp,hfp⟩ := hx p (mem_filter.mp hp).2
  obtain ⟨hdq,hfq⟩ := hx q (mem_filter.mp hq).2
  exact ⟨p,q,fun e => hne (mark_eq d hl e (hdp.trans hdq.symm)),hfp,hfq⟩

variable (W : Fin 3 → Finset V)
    (hw : ∀ s, Connected (fun v => (d (v,false), d (v,true))) (W s))
    (hu : ∀ v, ∃ s, v ∉ W s)

omit [Fintype V] [DecidableEq V] in
include hw hu in
theorem twist_two (g : I → Bool) (i j : I) (h : g i ≠ g j) :
    ∃ v w, v ≠ w ∧ g (d (v,false)) ≠ g (d (v,true)) ∧ g (d (w,false)) ≠ g (d (w,true)) := by
  have hx (s) : ∃ v ∈ W s, g (d (v,false)) ≠ g (d (v,true)) := by
    by_contra! hn
    exact h (hw s g hn i j)
  obtain ⟨v,_,hv⟩ := hx 0
  obtain ⟨s,hs⟩ := hu v
  obtain ⟨w,hw',hw''⟩ := hx s
  exact ⟨v,w,fun e => hs (e.symm ▸ hw'),hv,hw''⟩

omit [DecidableEq V] in
include ha hl hw hu in
theorem twist_move (p : V × Bool) : p.1 ≠ (a p).1 := by
  classical
  intro h
  have hp : a p = p := mark_eq d hl h.symm ((ha _ _).mp Equiv.Perm.SameCycle.rfl.apply_left)
  have huniq (q) (he : d q = d p) : q = p := by
    obtain ⟨k,hk⟩ := ((ha p q).mpr he.symm).exists_nat_pow_eq
    rw [← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,hp]
  have hdiff : d p ≠ d (twin p) := by
    obtain ⟨v,b⟩ := p
    cases b
    · exact hl v
    exact (hl v).symm
  let y := fun i => decide (i = d p)
  obtain ⟨v,w,hvw,hv,hw'⟩ := twist_two d W hw hu y (d p) (d (twin p))
    (by simp [y,hdiff.symm])
  have hs (x) (hx : y (d (x,false)) ≠ y (d (x,true))) : x = p.1 := by
    by_cases h₁ : d (x,false) = d p
    · exact congrArg Prod.fst (huniq _ h₁)
    have h₂ : d (x,true) = d p := by
      by_contra hn
      simp [y,h₁,hn] at hx
    exact congrArg Prod.fst (huniq _ h₂)
  exact hvw ((hs v hv).trans (hs w hw').symm)

include ha hl hw hu in
theorem twist_four (t : V × Bool → Bool)
    (f : V × Bool → Bool) (hf : PathSubtour.Nonconstant f) :
    4 ≤ (univ.filter fun j : (V × Bool) × Bool => f j.1 ≠ f (squareCaps a t j).1).card := by
  apply squareCaps_four_of_two
  by_cases h : ∃ p, f p ≠ f (a p)
  · exact Or.inl (two_steps d a ha hl f h)
  push_neg at h
  refine Or.inr ⟨h,?_⟩
  obtain ⟨y,rfl⟩ := rotation_constant d a ha f h
  obtain ⟨i,j,hij⟩ := hf
  exact twist_two d W hw hu y (d i) (d j) hij

#print axioms twist_four
#print axioms twist_move

end
end RailBridge
