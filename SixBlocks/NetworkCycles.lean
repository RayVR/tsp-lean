import SixBlocks.LinkCounts

/-!
# A common list of repaired rows

Each block responds to the colors of the six links at its ports.
The link repairs do not depend on the block choices.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank CycleMixture

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    [Nonempty B] {a : B × Hub ≃ E × Bool}
    {W F : B → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (F i)]
    {d : ∀ i, F i → W i × W i} {t : ∀ i, Hub → W i}
    {k m : B → ℕ} {T : ∀ i, Fin (m i) → Fin 3 → F i}

theorem varied_cycles (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 4)
    (hc : ∀ i, Choices (d i) (t i) (k i) (T i)) (hk : ∀ i, 8 ≤ k i) :
    let N := (allCycles (baseSix a)).card
    ∃ (p : Samples (baseSix a) → Sigma F ⊕ E → Bool)
      (L : Samples (baseSix a) × Bool → Finset (Sigma F ⊕ E)),
      (∀ j b, EvenState (varied a d t) (color (p j) b)) ∧
      (∀ j, Connected (varied a d t) (color (p j.1) j.2 ∪ L j)) ∧
      (∀ j e, p j (.inr e) = ink j.1 e) ∧
      (∀ u, copies L (.inl u) ≤ 15 * N / 4) ∧
      ∀ e, copies L (.inr e) ≤ 2 * N := by
  intro N
  obtain ⟨Z,hZ,hcZ⟩ := link_repairs (quotient_even a) h6
  have he (i) (x : ↥(allCycles (baseSix a))) (b) :
      Even (color (atPorts a (ink x) i) b).card := by
    rw [port_card hd]
    exact CycleMidpoint.degree_even (ink_even (quotient_even a) x b) i
  choose y U hy hU using fun i x => (hc i).respond (hk i) (hr i) _ (he i x)
  let p (j : Samples (baseSix a)) := assign (ink j.1) (fun i => y i j.1 j.2.2)
  let L (j : Samples (baseSix a) × Bool) :=
    patch (Z j) (fun i => U i j.1.1 (j.1.2.2,j.2))
  refine ⟨p,L,?_,fun j => patch_connect (hZ j) (fun i => (hy i _ _ _).2),
    fun _ _ => rfl,?_,fun e => ?_⟩
  · intro j b f
    unfold p
    rw [varied_sum]
    exact sum_eq_zero fun i _ => (hy i _ _ _).1 (fun v => f ⟨i,v⟩)
  · rintro ⟨i,e⟩
    simpa [L,copies,patch] using internal_rate hd h6 i (U i) (hU i) e
  simpa [L,copies,patch] using hcZ e

#print axioms varied_cycles

end
end RailBridge.SixBlock
