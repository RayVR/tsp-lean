import XorCorners
import TwoFreeRank

/-!
# Two decompositions into paths at a four-edge boundary

Each decomposition splits the internal edges into two connected sets.
Each set has two incidences at each child, with the external pins included.
A third sample uses the symmetric difference of two such sets.
Add the complements of the three samples.
-/

namespace CutParityLaw

open Finset RailBridge

variable {I B : Type} [Fintype B] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

/-- A partition of the edges into two paths through the children.
The root pattern specifies the two ends of each path. -/
structure PathPair (u : Fin 4 → I × Fin 4) (e : B → (I × Fin 4) × (I × Fin 4)) where
  root : Pattern
  child : I → Pattern
  edges : Finset B
  pair : root.1 < 3
  pairs : ∀ i, (child i).1 < 3
  pins : ∀ j, parity (child (u j).1) (u j).2 = parity root j
  ends : ∀ b, (parity (child (e b).1.1) (e b).1.2 = true ↔ b ∈ edges) ∧
    (parity (child (e b).2.1) (e b).2.2 = true ↔ b ∈ edges)
  connected : Connected (lower e) edges
  other : Connected (lower e) edgesᶜ

namespace PathPair

variable (A D : PathPair u e)

def sample (F : Finset B) (x : Fin 3 × Bool) : Finset B :=
  univ.filter fun b => combineBit (decide (b ∈ A.edges)) (decide (b ∈ F)) x

theorem sample_connected (x : Fin 3 × Bool) (hx : x.1 ≠ 2) :
    Connected (lower e) (A.sample D.edges x) := by
  rcases x with ⟨k,b⟩
  have h : k = 0 ∨ k = 1 := by change k ≠ 2 at hx; omega
  rcases h with rfl | rfl <;> cases b
  · simpa [sample,combineBit] using A.connected
  · simpa [sample,combineBit,compl_eq_univ_sdiff,sdiff_eq_filter] using A.other
  · simpa [sample,combineBit] using D.connected
  · simpa [sample,combineBit,compl_eq_univ_sdiff,sdiff_eq_filter] using D.other

theorem residual (b : B) :
    b ∈ A.sample D.edges (2,false) ↔ b ∉ A.sample D.edges (2,true) := by
  simp [sample,combineBit]

theorem half (F : Finset B) (b : B) :
    (∑ x, if b ∈ A.sample F x then (1/6:ℝ) else 0) = 1/2 := by
  have he (k : Fin 3) :
      (∑ s, if b ∈ A.sample F (k,s) then (1/6:ℝ) else 0) = 1/6 := by
    let z := if k = 0 then decide (b ∈ A.edges)
      else if k = 1 then decide (b ∈ F) else decide (b ∈ A.edges) ^^ decide (b ∈ F)
    simp only [sample,mem_filter,mem_univ,true_and,combineBit]
    change (∑ s, if Bool.xor z s = true then (1/6:ℝ) else 0) = _
    cases z <;> simp [Fintype.sum_bool]
  rw [Fintype.sum_prod_type]
  simp_rw [he]
  norm_num

theorem incidence (x : Fin 3 × Bool) :
    (∀ j, parity (combine (A.child (u j).1) (D.child (u j).1) x) (u j).2 =
      parity (combine A.root D.root x) j) ∧
    (∀ b, (parity (combine (A.child (e b).1.1) (D.child (e b).1.1) x) (e b).1.2 = true ↔
        b ∈ A.sample D.edges x) ∧
      (parity (combine (A.child (e b).2.1) (D.child (e b).2.1) x) (e b).2.2 = true ↔
        b ∈ A.sample D.edges x)) := by
  constructor
  · intro j
    rw [parity_combine _ _ (A.pairs _) (D.pairs _),parity_combine _ _ A.pair D.pair,
      A.pins,D.pins]
  intro b
  have hi {p : Bool} {s : Finset B} (h : p = true ↔ b ∈ s) : p = decide (b ∈ s) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact h
  rw [parity_combine _ _ (A.pairs _) (D.pairs _),parity_combine _ _ (A.pairs _) (D.pairs _),
    hi (A.ends b).1,hi (D.ends b).1,hi (A.ends b).2,hi (D.ends b).2]
  simp only [sample,mem_filter,mem_univ,true_and,iff_self,and_self]

variable [Fintype I] [DecidableEq I] [Nonempty I]

/-- Two equal states must be zero or one. -/
theorem rule (hu : Function.Bijective (pinList u e))
    (hr : RegularShore (lower e) (Prod.fst ∘ u))
    (hroot : A.root.1 = D.root.1 → A.root.1 ≠ 2)
    (hchild : ∀ i, (A.child i).1 = (D.child i).1 → (A.child i).1 ≠ 2) :
    HasRule u e (combineCorner A.root D.root) := by
  exact hasRule_of_samples hu hr (c := fun i => combineCorner (A.child i) (D.child i))
    (r := combine A.root D.root) (t := fun x i => combine (A.child i) (D.child i) x)
    (fun _ => by norm_num) (by norm_num [Fintype.sum_prod_type,Fintype.sum_bool])
    (combine_projects _ _ A.pair D.pair hroot)
    (fun i => combine_projects _ _ (A.pairs i) (D.pairs i) (hchild i))
    (A.half D.edges) (two_free_rank hr _ (A.sample_connected D) (A.residual D)) (A.incidence D)

#print axioms rule

end PathPair

/-- For each ordered pair of root states, select two decompositions.
At a child, permit state two in a maximum of one decomposition. -/
def PathChoices (u : Fin 4 → I × Fin 4) (e : B → (I × Fin 4) × (I × Fin 4)) : Prop :=
  ∀ s t : Fin 4, s < 2 → t < 2 → ∃ A D : PathPair u e,
    A.root.1 = s ∧ D.root.1 = t ∧ ∀ i, (A.child i).1 = (D.child i).1 → (A.child i).1 ≠ 2

/-- Use two decompositions with states zero and one at the root.
Do not use state two at a child. -/
theorem pathChoices_of_two (A D : PathPair u e) (ha : A.root.1 = 0) (hd : D.root.1 = 1)
    (hA : ∀ i, (A.child i).1 ≠ 2) (hD : ∀ i, (D.child i).1 ≠ 2) : PathChoices u e := by
  have h (s : Fin 4) (hs : s < 2) :
      ∃ F : PathPair u e, F.root.1 = s ∧ ∀ i, (F.child i).1 ≠ 2 := by
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · exact ⟨A,ha,hA⟩
    exact ⟨D,hd,hD⟩
  intro s t hs ht
  obtain ⟨F,hf,hf'⟩ := h s hs
  obtain ⟨G,hg,_⟩ := h t ht
  exact ⟨F,G,hf,hg,fun i _ => hf' i⟩

/-- The three root laws use states (0,1), (1,1) and (0,0). -/
theorem PathChoices.connector [Fintype I] [DecidableEq I] (h : PathChoices u e)
    (hu : Function.Bijective (pinList u e)) (hr : RegularShore (lower e) (Prod.fst ∘ u)) :
    Connector u e := by
  haveI : Nonempty I := ⟨(u 0).1⟩
  intro k
  let s : Fin 3 → Fin 4 := ![0,1,0]
  let t : Fin 3 → Fin 4 := ![1,1,0]
  have hs : ∀ k, s k < 2 := by unfold s; decide
  have ht : ∀ k, t k < 2 := by unfold t; decide
  obtain ⟨A,D,ha,hd,hc⟩ := h (s k) (t k) (hs k) (ht k)
  have hroot : A.root.1 = D.root.1 → A.root.1 ≠ 2 := by have := hs k; omega
  have heq : combineCorner A.root D.root = k := by
    rw [combineCorner,ha,hd]
    exact (show ∀ i, (if s i ≠ t i then (0 : Fin 3) else if s i = 1 then 1 else 2) = i by
      unfold s t
      decide) k
  exact heq ▸ A.rule D hu hr hroot hc

#print axioms pathChoices_of_two
#print axioms PathChoices.connector

end CutParityLaw
