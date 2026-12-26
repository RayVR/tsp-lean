import PathSwap

/-!
# Two root divisions suffice for the three parent laws

One path decomposition accepts the uniform input law. It also
accepts the law with two pairs of that division and two constant
patterns. At most one child needs a nonuniform law. If necessary,
change the decomposition to obtain a child that permits this law.
-/

namespace CutParityLaw

open Finset RailBridge
noncomputable section
local notation "𝔽" => ZMod 2

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

namespace PathPair

theorem compatible (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (hn : 2 ≤ Fintype.card I) (a : 𝔽) :
    ∃ (D : PathPair u e) (w : I) (z : I → 𝔽), D.root = A.root ∧
      ∑ i, z i = a ∧ (∀ i, i ≠ w → z i = 1) ∧
      (∀ i, z i ≠ 1 → (D.child i).1 ≠ 2) := by
  obtain ⟨D,hD,w,hw⟩ : ∃ D : PathPair u e, D.root = A.root ∧ ∃ w, (D.child w).1 ≠ 2 := by
    by_cases h : ∃ w, (A.child w).1 ≠ 2
    · exact ⟨A,rfl,h⟩
    push_neg at h
    obtain ⟨D,he,w,hw⟩ := A.switch hu hn
    exact ⟨D,he,w,by rwa [h] at hw⟩
  let c := a + ∑ _ : I, (1 : 𝔽)
  refine ⟨D,w,fun i => 1 + if i = w then c else 0,hD,?_,?_,?_⟩
  · rw [sum_add_distrib]
    simp only [sum_ite_eq',mem_univ,if_true,c]
    rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  · intro i hi
    simp [hi]
  intro i hi
  by_cases h : i = w
  · exact h.symm ▸ hw
  simp [h] at hi

theorem root_input (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (hr : RegularShore (lower e) (Prod.fst ∘ u)) (hn : 2 ≤ Fintype.card I)
    (f : Fin 4 → Bool) (hf : (∑ j, bit (f j)) = 0) (ha : turn A.root f ≠ 1 → A.root.1 ≠ 2) :
    HasRule u e (output A.root (turn A.root f)) := by
  obtain ⟨D,_,z,hd,hz,_,ht⟩ := A.compatible hu hn (turn A.root f)
  rw [← hd] at ha hz ⊢
  exact D.rule_of_turns hu hr f hf ha z hz ht

/-- Any decomposition into two paths gives the uniform six pairs at the root. -/
theorem uniform (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (hr : RegularShore (lower e) (Prod.fst ∘ u)) (hn : 2 ≤ Fintype.card I) :
    HasRule u e 0 := by
  have h : ∀ p : Pattern, p.1 < 3 → ∃ q : Pattern,
      (∑ j, bit (parity q j)) = 0 ∧ turn p (parity q) = 1 := by
    simp only [turn,Fin.sum_univ_four]
    decide
  obtain ⟨q,hq,ht⟩ := h A.root A.pair
  simpa [ht,output] using A.root_input hu hr hn _ hq (fun h => (h ht).elim)

/-- The same paths support the nonuniform law with their division at the root. -/
theorem aligned (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (hr : RegularShore (lower e) (Prod.fst ∘ u)) (hn : 2 ≤ Fintype.card I)
    (ha : A.root.1 ≠ 2) :
    HasRule u e (if A.root.1 = 1 then 1 else 2) := by
  have h : ∑ _ : Fin 4, bit false = 0 := by simp [bit]
  simpa [turn,output,bit] using A.root_input hu hr hn (fun _ => false) h (fun _ => ha)

/-- The two decompositions have no restrictions at any child. -/
theorem connector (A D : PathPair u e) (ha : A.root.1 = 0) (hd : D.root.1 = 1)
    (hu : Function.Bijective (pinList u e)) (hr : RegularShore (lower e) (Prod.fst ∘ u))
    (hn : 2 ≤ Fintype.card I) : Connector u e := by
  intro k
  fin_cases k
  · exact A.uniform hu hr hn
  · simpa [hd] using D.aligned hu hr hn (by omega)
  simpa [ha] using A.aligned hu hr hn (by omega)

#print axioms uniform
#print axioms aligned
#print axioms connector

end PathPair
end
end CutParityLaw
