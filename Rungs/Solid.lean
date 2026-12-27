import Rungs.Splice

/-!
# Connectivity across the new cut
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V W E F H K : Type} [Fintype E] [Fintype F] [Fintype H] [Fintype K]
variable {g : E → V × V} {l : F → W × W}
    {a : Option H → Pin → V} {b : Option K → Pin → W} {π : Pin ≃ Pin}
    {t : H ⊕ K → 𝔽} {u v : 𝔽} {x : E → Bool} {y : F → Bool}
    {s : Option H → Use} {z : Option K → Use}

omit [Fintype H] [Fintype K] in
theorem carry (a : Pin → V) (b : Pin → W) (u : 𝔽) (s : Use)
    (f : V → Bool) (h : W → Bool)
    (he : ∀ p, mark u s p = true → f (a p) = h (b p))
    (hh : ∀ w w', h w = h w') : joined a u s f := by
  intro i hi
  exact (he (false,i) ((active_pair u s i).1.trans hi)).trans
    ((hh _ _).trans (he (true,i+u) ((active_pair u s i).2.trans hi)).symm)

/-- One side always withholds the new cut from its own connectivity test.
It connects the selected pins of the other side. -/
theorem splice_realizes {d : Option (H ⊕ K)} (hs : samePins π u v s z)
    (hx : Realizes g a (includeAt u (t ∘ Sum.inl)) (some (leftSlot d)) x s)
    (hy : Realizes l b (includeAt v (t ∘ Sum.inr)) (some (rightSlot d)) y z) :
    Realizes (splice g a l b π) (remaining a b) t d
      (splicedRow x y u s) (useRest s z) := by
  refine ⟨splice_even hs hx.even hy.even,?_⟩
  intro f he hm
  let A := f ∘ Sum.inl
  let B := f ∘ Sum.inr
  have le (p) (hp : mark u (s none) p = true) : A (a none p) = B (b none (π p)) :=
    he (.inr (.inr p)) hp
  have re (p) (hp : mark v (z none) p = true) : B (b none p) = A (a none (π.symm p)) := by
    obtain ⟨q,rfl⟩ := π.surjective p
    rw [π.symm_apply_apply]
    exact (le q ((hs q).symm.trans hp)).symm
  have left (h : leftSlot d = none ∨ joined (a none) u (s none) A) :
      ∀ x y, A x = A y := by
    apply hx.connected A (fun i hi => he (.inl i) hi)
    rintro (_|i) hi
    · exact h.resolve_left fun h0 => hi (congrArg some h0.symm)
    exact hm (.inl i) fun hd => hi (by rw [← hd]; rfl)
  have right (h : rightSlot d = none ∨ joined (b none) v (z none) B) :
      ∀ x y, B x = B y := by
    apply hy.connected B (fun i hi => he (.inr (.inl i)) hi)
    rintro (_|i) hi
    · exact h.resolve_left fun h0 => hi (congrArg some h0.symm)
    exact hm (.inr i) fun hd => hi (by rw [← hd]; rfl)
  obtain ⟨hl,hr⟩ : (∀ i j, A i = A j) ∧ (∀ i j, B i = B j) := by
    have hn : leftSlot d = none ∨ rightSlot d = none := by
      rcases d with _|i|j <;> first | exact .inl rfl | exact .inr rfl
    rcases hn with h|h
    · have ha := left (.inl h)
      exact ⟨ha,right (.inr (carry _ (a none ∘ π.symm) v _ B A re ha))⟩
    have hb := right (.inl h)
    exact ⟨left (.inr (carry _ (b none ∘ π) u _ A B le hb)),hb⟩
  obtain ⟨p,hp⟩ := used u (s none)
  have cross (i j) : A i = B j := (hl _ _).trans ((le p hp).trans (hr _ _))
  rintro (i|i) (j|j)
  · exact hl _ _
  · exact cross _ _
  · exact (cross _ _).symm
  · exact hr _ _

#print axioms splice_realizes

end
end RailBridge.Rungs
