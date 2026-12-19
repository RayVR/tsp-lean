import SwitchSeparator
import GapPorts

/-!
# Sufficient conditions on the quotient graph

Use one site for each cycle. An oriented rail is a rail with a choice of end.
In a simple graph the two sites specify the oriented rail.
-/

namespace CircuitSwitch

open Finset

variable {I E : Type}

/-- The site graph has no loops or parallel edges. -/
def Simple (s : E × Bool → I) : Prop :=
  Function.Injective (fun z => (s z,s (z.1,!z.2)))

/-- Deletion of the marked rails gives a 3-vertex-connected graph. -/
def After [Fintype I] [DecidableEq I] (s : E × Bool → I) (M : Finset E) : Prop :=
  ∀ A B : Finset I, A.Nonempty → B.Nonempty → Disjoint A B →
    (∀ e ∉ M, ∀ b, s (e,b) ∈ A → s (e,!b) ∉ B) → 3 ≤ (A ∪ B)ᶜ.card

variable {s : E × Bool → I} {M : Finset E} {r : I × Fin 4 → E × Bool}

theorem Simple.no_loop (h : Simple s) (e : E) : s (e,false) ≠ s (e,true) := by
  intro he
  have hne : (e,false) = (e,true) := h (by simp [he])
  simp at hne


/-- Each active port connects to an active port at a different site. -/
private theorem other (hc : ∀ z : E × Bool, z.1 ∉ M ↔ ∃ u, r u = z) (hs : Simple s) (hr : ∀ i k, s (r (i,k)) = i)
    (i : I) (k : Fin 4) : ∃ j l, i ≠ j ∧ Gaps.rail r i k = Gaps.rail r j l := by
  rcases h1 : r (i,k) with ⟨e,b⟩
  have he : e ∉ M := by
    have hh : (r (i,k)).1 ∉ M := (hc _).mpr ⟨(i,k),rfl⟩
    simpa [h1] using hh
  obtain ⟨⟨j,l⟩,hj⟩ := (hc (e,!b)).mp he
  refine ⟨j,l,?_,by simp [Gaps.rail,h1,hj]⟩
  rw [← hr i k,← hr j l,h1,hj]
  cases b
  · exact hs.no_loop e
  exact (hs.no_loop e).symm

private theorem gap_other_end (hi : Function.Injective r) {i j : I} (hne : i ≠ j)
    (hr : ∀ i k, s (r (i,k)) = i) {k l} (he : Gaps.rail r i k = Gaps.rail r j l) :
    s (Gaps.rail r i k,!(r (i,k)).2) = j := by
  have hdiff : (r (i,k)).2 ≠ (r (j,l)).2 :=
    fun ht => hne (congrArg Prod.fst (hi (Prod.ext he ht)))
  have hb := (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ hdiff
  rw [hb,he]
  exact hr _ _

/-- Two active rails between the same two different sites use the same port index. -/
private theorem common (hi : Function.Injective r) (hs : Simple s) (hr : ∀ i k, s (r (i,k)) = i)
    (i j : I) (hne : i ≠ j) (k l m n : Fin 4)
    (he : Gaps.rail r i k = Gaps.rail r j l) (hf : Gaps.rail r i m = Gaps.rail r j n) :
    k = m := by
  have hrm : r (i,k) = r (i,m) :=
    hs (Prod.ext ((hr i k).trans (hr i m).symm)
      ((gap_other_end hi hne hr he).trans (gap_other_end hi hne hr hf).symm))
  exact congrArg Prod.snd (hi hrm)

variable [Fintype I] [DecidableEq I]

/-- Three-vertex connectivity after removal of `M` gives `ThreeConnected` on active rails. -/
private theorem three (hc : ∀ z : E × Bool, z.1 ∉ M ↔ ∃ u, r u = z) (ht : After s M) (hr : ∀ i k, s (r (i,k)) = i) :
    ThreeConnected (Gaps.rail r) := by
  intro A B ha hb hd hn
  refine ht A B ha hb hd ?_
  intro e he b hi hj
  obtain ⟨⟨i,k⟩,hi'⟩ := (hc (e,b)).mp he
  obtain ⟨⟨j,l⟩,hj'⟩ := (hc (e,!b)).mp he
  rw [← hi',hr] at hi
  rw [← hj',hr] at hj
  exact hn i hi j hj k l (by simp [Gaps.rail,hi',hj'])

/-- The active rails are protected if the graph is simple and stays connected after two site deletions. -/
theorem After.protected (hi : Function.Injective r)
    (hc : ∀ z : E × Bool, z.1 ∉ M ↔ ∃ u, r u = z) (hs : Simple s) (ht : After s M)
    (hr : ∀ i k, s (r (i,k)) = i) : Protected (Gaps.rail r) :=
  (three hc ht hr).protected_rails (other hc hs hr) (common hi hs hr)

#print axioms After.protected

end CircuitSwitch
