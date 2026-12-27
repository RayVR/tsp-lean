import TripleLines.SevenCuts
import TripleLines.SplitCuts
import CycleTours

/-!
# Payment for lost connections in a piece with six Hamiltonian factors
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

variable {V W E F Y : Type} [Fintype V] [DecidableEq V] [Fintype W] [Fintype E]
    [DecidableEq E] [Fintype F] [DecidableEq Y]
    {g : E ⊕ Fin 3 → V × V} {k : E ⊕ Fin 3 → Fin 4}
    {h : F → W × W} {a : Fin 3 → W × W} {r : Fin 3 → F → Bool}

theorem Proper.factor_rows {D : Type} [Fintype D] [DecidableEq D]
    {g : D → V × V} {k : D → Fin 4} (hp : Proper g k)
    (hh : ∀ j b, Connected g (color (cut k j) b)) : SixRows g (cut k) := by
  refine ⟨fun j b => even_of_degree_two (fun v => two_at_star hp v j b),?_⟩
  intro Z _ P f hf
  left
  apply sum_eq_zero
  intro i _
  have he : Flat g (color (cut k i.1) i.2) (f i) := fun e he => hf i e (.inl he)
  have hc : (univ.image (f i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    exact he.constant (hh _ _) x y
  exact Nat.sub_eq_zero_of_le hc

/-- Each split contributes a cut. A common set of internal edges
pays two units per split and three more units in all. -/
theorem split_price (hp : Proper g k)
    (hc : ∀ b, (∀ t, 2 ≤ minority b t) → ∀ d,
      4 ≤ ((univ.filter fun e => k e ≠ d) ∩ changes g b).card)
    (hs : Function.Injective (fun t : Fin 3 × Bool => side (g (.inr t.1)) t.2))
    (hk : Function.Injective (fun u => k (.inr u)))
    (ht : SixRows g (cut k)) (f : Fin 3 × Bool → V → Y)
    (hf : ∀ i e, Sum.inl e ∈ color (cut k i.1) i.2 → f i (g (.inl e)).1 = f i (g (.inl e)).2)
    (B : Finset (Fin 3 × Bool)) (hne : 0 < B.card) (hm : B.card ≤ 3)
    (hd : ∀ i ∈ B, (color (ports (cut k) i.1) i.2).card = 2 ∧
        ∀ u ∈ color (ports (cut k) i.1) i.2, f i (g (.inr u)).1 ≠ f i (g (.inr u)).2) :
    2 * B.card + 3 ≤ (changes (g ∘ Sum.inl) (fun v i => f i v)).card := by
  classical
  choose t ht' using fun i => (small_ports hk i).1
  let b (i : Fin 3 × Bool) (v : V) := decide (f i v = f i (g (.inr (t i))).1)
  have hb (i) (e) (he : Sum.inl e ∈ color (cut k i.1) i.2) :
      b i (g (.inl e)).1 = b i (g (.inl e)).2 := by simp [b,hf i e he]
  have hu (i) (hi : i ∈ B) :
      ∀ u ∈ color (ports (cut k) i.1) i.2, b i (g (.inr u)).1 ≠ b i (g (.inr u)).2 := by
    have hne := (hd i hi).2 (t i) (ht' i)
    exact ((two_pin_changes hk (ht.even _ _) (hb i)).resolve_left
      (fun h => by simpa [b,Ne.symm hne] using h _ (ht' i))).2
  let c v i := f i v
  have hsame (i) (_ : i ∈ B) (u v) (he : c u = c v) : b i u = b i v := by
    have hx : f i u = f i v := congrFun he i
    simp [b,hx]
  have H := cut_union ht.cuts c B b hne hm hsame
    (fun i hi => split_eight hp hc hs hk (hb i) (hd i hi).1 (hu i hi))
    (fun i hi j hj => split_difference hp hc hs hk (hb i) (hd i hi).1 (hu i hi)
      (hb j) (hd j hj).1 (hu j hj))
  have he : (changes g c).card =
      (changes (g ∘ Sum.inl) c).card + (changes (g ∘ Sum.inr) c).card := by
    simp [changes,card_filter,Fintype.sum_sum_type]
  have h₃ := card_le_univ (changes (g ∘ Sum.inr) c)
  rw [Fintype.card_fin] at h₃
  change 2 * B.card + 3 ≤ (changes (g ∘ Sum.inl) c).card
  omega

#print axioms split_price

end
end RailBridge.PairRank
