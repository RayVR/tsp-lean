import SixBlocks.NetworkCycles
import SixBlocks.PinchPrice
import SixBlocks.Junctions

/-!
# Repairs for disjoint pairs of links

Each pair gives a new city. The two links can be far apart.
All pairs use the same list of complementary rows.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank CycleMixture FractionalCuts TSPRealTours

variable {B D K : Type} [Fintype B] [Fintype D] [Fintype K]
    [DecidableEq B] [DecidableEq D] [DecidableEq K]
    {a : B × Hub ≃ (D ⊕ K × Bool) × Bool}
    {W F : B → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (F i)]
    {d : ∀ i, F i → W i × W i} {t : ∀ i, Hub → W i}
    {k m : B → ℕ} {T : ∀ i, Fin (m i) → Fin 3 → F i}

theorem pair_cycles [Nonempty B] (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 4)
    (hc : ∀ i, Choices (d i) (t i) (k i) (T i)) (hk : ∀ i, 8 ≤ k i) :
    let N := (allCycles (baseSix a)).card
    let A := (Sigma F ⊕ D) ⊕ (K × Bool) × Bool
    ∃ (p : Samples (baseSix a) → A → Bool)
      (Z : Samples (baseSix a) × Bool → Finset A),
      (∀ j b, EvenState (junctions a d t) (color (p j) b)) ∧
      (∀ j, Connected (junctions a d t) (color (p j.1) j.2 ∪ Z j)) ∧
      ∀ e, copies Z e ≤
        Sum.elim (Sum.elim (fun _ => 15 * N / 4) (fun _ => 2 * N)) (fun _ => 4 * N) e := by
  intro N A
  let q := Equiv.sumAssoc (Sigma F) D (K × Bool)
  let g := varied a d t ∘ q
  obtain ⟨p,L,he,hL,hx,hI,hE⟩ := varied_cycles hd h6 hr hc hk
  let x j := p j ∘ q
  let Y j := univ.filter fun e => q e ∈ L j
  let w : Sigma F ⊕ D → ℕ := Sum.elim (fun _ => 15 * N / 4) (fun _ => 2 * N)
  have h (j : Samples (baseSix a) × Bool) : Connected g (color (x j.1) j.2 ∪ Y j) := by
    intro f hf
    apply hL j f
    intro e h'
    obtain ⟨u,rfl⟩ := q.surjective e
    exact hf u (by simpa [color,x,Y] using h')
  have hy (e) : copies Y e = copies L (q e) := by simp [Y,copies]
  have hw (e) : copies Y (.inl e) ≤ w e := by
    rw [hy]
    rcases e with u|e
    · exact hI u
    exact hE (.inl e)
  have hz (u) : copies Y (.inr u) ≤ 2 * N := (hy _).le.trans (hE (.inr u))
  have hm (i : K) : (∑ j : Samples (baseSix a) × Bool,
      if ∀ s, x j.1 (.inr (i,s)) ≠ j.2 then 1 else 0 : ℕ) ≤ 12 * N := by
    have hx' (j) (s) : x j (.inr (i,s)) = ink j.1 (.inr (i,s)) := hx j _
    simp only [hx']
    exact (two_misses (quotient_even a) h6 (baseSix_loopless hd)
      (fun s => .inr (i,s)) (by simp)).le
  letI : Nonempty (Sigma W) := ⟨⟨Classical.arbitrary B,t _ (false,0)⟩⟩
  obtain ⟨v,hv⟩ := card_pos.mp (card_allCycles_pos (baseSix a))
  have ha : Connected g univ :=
    connected_mono (h ((⟨v,hv⟩,0,0,false),false)) (subset_univ _)
  obtain ⟨Z,hZ,hcZ⟩ := pinch_repairs (b := 4 * N) ha h hw hz hm (by omega) (by omega)
  refine ⟨fun j => strands (x j),Z,fun j b => pinch_even ?_,hZ,hcZ⟩
  intro f
  have h' := he j b f
  simp only [color,sum_filter] at h' ⊢
  exact (Equiv.sum_comp q _).trans h'

#print axioms pair_cycles

end
end RailBridge.SixBlock
