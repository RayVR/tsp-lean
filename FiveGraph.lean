import GapGraph
import FiveExpansion

/-!
# The quotient graph on pentagons

A perfect matching supplies exactly one marked port at each site.
-/

namespace CircuitSwitch

open Finset

variable {I E : Type} [Fintype I] [DecidableEq I] {s : E × Bool → I} {M : Finset E}

def Perfect (s : E × Bool → I) (M : Finset E) : Prop :=
  ∀ i, ∃! z, s z = i ∧ z.1 ∈ M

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
  let r (z : I × Fin 4) := rotate p a (z.1,step z.2)
  have hi : Function.Injective r := by
    rintro ⟨i,k⟩ ⟨j,l⟩ he
    have heq : (i,step k) = (j,step l) := (rotate p a).injective he
    have hij : i = j := congrArg Prod.fst heq
    exact Prod.ext hij
      ((show ∀ x y, step x = step y → x = y by decide) k l (congrArg Prod.snd heq))
  have hc (z : E × Bool) : z.1 ∉ M ↔ ∃ u, r u = z := by
    constructor
    · obtain ⟨e,b⟩ := z
      intro hz
      obtain ⟨i,k,he⟩ := hm.single e b hz
      exact ⟨(i,k),he⟩
    rintro ⟨⟨i,k⟩,rfl⟩
    unfold r
    rw [hm]
    exact (show ∀ v, step v ≠ 0 by decide) k
  exact ⟨a,ha,After.protected hi hc hs ht (fun i k => hq i (step k))⟩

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
