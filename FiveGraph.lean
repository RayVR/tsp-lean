import SwitchSeparator
import FiveExpansion

/-!
# Sufficient conditions on the quotient graph

Use one site for each pentagon. An oriented rail is a rail with a choice of end.
In a simple graph the two sites specify the oriented rail.
-/

namespace CircuitSwitch

open Finset

variable {I E : Type}

/-- The site graph has no loops or parallel edges. -/
def Simple (s : E × Bool → I) : Prop :=
  Function.Injective (fun z => (s z,s (z.1,!z.2)))

def Perfect (s : E × Bool → I) (M : Finset E) : Prop :=
  ∀ i, ∃! z, s z = i ∧ z.1 ∈ M

/-- Deletion of the matching gives a 3-vertex-connected graph. -/
def After [Fintype I] [DecidableEq I] (s : E × Bool → I) (M : Finset E) : Prop :=
  ∀ A B : Finset I, A.Nonempty → B.Nonempty → Disjoint A B →
    (∀ e ∉ M, ∀ b, s (e,b) ∈ A → s (e,!b) ∉ B) → 3 ≤ (A ∪ B)ᶜ.card

variable {s : E × Bool → I} {M : Finset E} {q : (I × Fin 5) ≃ (E × Bool)}

theorem Simple.no_loop (h : Simple s) (e : E) : s (e,false) ≠ s (e,true) := by
  intro he
  have hne : (e,false) = (e,true) := h (by simp [he])
  simp at hne

theorem Marked.other (hm : Marked q M) (hs : Simple s) (hq : ∀ i k, s (q (i,k)) = i)
    (i : I) (k : Fin 4) : ∃ j l, i ≠ j ∧ active q i k = active q j l := by
  rcases h : q (i,step k) with ⟨e,b⟩
  have he : e ∉ M := by
    have hh : (q (i,step k)).1 ∉ M := by
      rw [hm]
      exact (show ∀ v, step v ≠ 0 by decide) k
    simpa [h] using hh
  obtain ⟨j,l,hj⟩ := hm.single e (!b) he
  refine ⟨j,l,?_,by simp [active,h,hj]⟩
  rw [← hq i (step k),← hq j (step l),h,hj]
  cases b
  · exact hs.no_loop e
  exact (hs.no_loop e).symm

private theorem other_end {i j : I} (hne : i ≠ j) (hq : ∀ i k, s (q (i,k)) = i)
    {k l} (he : active q i k = active q j l) :
    s (active q i k,!(q (i,step k)).2) = j := by
  have hdiff : (q (i,step k)).2 ≠ (q (j,step l)).2 :=
    fun ht => hne (congrArg Prod.fst (q.injective (Prod.ext he ht)))
  have hb := (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ hdiff
  rw [hb,he]
  exact hq _ _

theorem Simple.common (hs : Simple s) (hq : ∀ i k, s (q (i,k)) = i)
    (i j : I) (hne : i ≠ j) (k l m n : Fin 4)
    (he : active q i k = active q j l) (hf : active q i m = active q j n) : k = m := by
  have h : q (i,step k) = q (i,step m) :=
    hs (Prod.ext ((hq i _).trans (hq i _).symm)
      ((other_end hne hq he).trans (other_end hne hq hf).symm))
  have heq : step k = step m := congrArg Prod.snd (q.injective h)
  exact (show ∀ x y, step x = step y → x = y by decide) _ _ heq

variable [Fintype I] [DecidableEq I]

theorem After.three (h : After s M) (hm : Marked q M) (hq : ∀ i k, s (q (i,k)) = i) :
    ThreeConnected (active q) := by
  intro A B ha hb hd hn
  refine h A B ha hb hd ?_
  intro e he b hi hj
  obtain ⟨i,k,hi'⟩ := hm.single e b he
  obtain ⟨j,l,hj'⟩ := hm.single e (!b) he
  rw [← hi',hq] at hi
  rw [← hj',hq] at hj
  exact hn i hi j hj k l (by simp [active,hi',hj'])

theorem Perfect.suitable (h : Perfect s M) (hs : Simple s) (ht : After s M)
    (p : (E × Bool) ≃ (I × Fin 5)) (hp : ∀ z, (p z).1 = s z) : Suitable p M := by
  have hh (i) : ∃ a, ∀ k, (p.symm (i,k)).1 ∈ M ↔ k = a := by
    obtain ⟨z,⟨hz,hm⟩,hu⟩ := h i
    refine ⟨(p z).2,fun k => ⟨fun hk => ?_,fun hk => ?_⟩⟩
    · have he := hu (p.symm (i,k)) ⟨by rw [← hp,Equiv.apply_symm_apply],hk⟩
      rw [← he,Equiv.apply_symm_apply]
    · have he : (i,k) = p z := Prod.ext ((hp z).trans hz).symm hk
      rwa [he,Equiv.symm_apply_apply]
  choose a ha using hh
  have hm := rotate_marked p a ha
  have hq (i k) : s (rotate p a (i,k)) = i := by simp [← hp,rotate]
  exact ⟨a,ha,(ht.three hm hq).protected_rails (hm.other hs hq) (hs.common hq)⟩

#print axioms After.three
#print axioms Perfect.suitable

end CircuitSwitch

/-!
## Three disjoint perfect matchings on the graph of pentagons

The cyclic order at each site is arbitrary.
A rail can be in one matching or in none.
-/

namespace CircuitSwitch

open Finset RailBridge RailBridge.Subdivision RailMixture FractionalCuts
open TourCertificate TSPRealTours

variable {I E W : Type} [Fintype I] [DecidableEq I] [DecidableEq E]

/-- The graph is simple and has three disjoint perfect matchings.
The removal of each matching gives a 3-vertex-connected graph. -/
def ThreeMatchings (s : E × Bool → I) : Prop :=
  Simple s ∧ ∃ M : Fin 3 → Finset E,
    (∀ j, Perfect s (M j)) ∧ (∀ j, After s (M j)) ∧
      ∀ i j, i ≠ j → Disjoint (M i) (M j)

variable [Fintype E] [Fintype W] [DecidableEq W] {s : E × Bool → I}

omit [Fintype I] [DecidableEq I] [DecidableEq E] [Fintype E] in
private theorem loop_of_simple (hs : Simple s)
    (p : (E × Bool) ≃ (I × Fin 5)) (hp : ∀ z, (p z).1 = s z) :
    ∀ e, (p (e,false)).1 ≠ (p (e,true)).1 := by
  intro e
  rw [hp,hp]
  exact hs.no_loop e

theorem ThreeMatchings.expansion (h : ThreeMatchings s)
    (p : (E × Bool) ≃ (I × Fin 5)) (hp : ∀ z, (p z).1 = s z)
    (C : Equiv.Perm (E × Bool)) (hc : ∀ z, p (C z) = ((p z).1,(p z).2 + 1))
    (r : W) (L : E → List W) (hall : ∀ e, (L e).Nodup)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (hcard : 3 ≤ Fintype.card W) :
    ∃ x : W → W → ℝ, SubtourFeasible x ∧
      (∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L C c / 2) ∧
      ∃ t : ℕ, 0 < t ∧ EqualTours r x t ∧ ∃ F : Fin (3*t) → W → W → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * t * x u v := by
  obtain ⟨hs,M,hm,ha,hd⟩ := h
  refine pentagon_expansion p C hc (loop_of_simple hs p hp) M
    (fun j => (hm j).suitable hs (ha j) p hp) ?_ r L hall hdisj hcover hL hcard
  intro e
  have he : (univ.filter fun j => e ∈ M j).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    by_contra hne
    exact disjoint_left.mp (hd j k hne) (mem_filter.mp hj).2 (mem_filter.mp hk).2
  rw [Fintype.card_fin]
  omega

#print axioms ThreeMatchings.expansion

end CircuitSwitch
