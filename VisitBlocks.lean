import ShortVisit

/-!
# Substitution for walks with a repeated visit

On a simple block it suffices to find one short walk per pair.
The six choices need no common decomposition. Each child that
can start with any pair gives the same guarantee to the parent.
-/

namespace CutParityLaw.Six
open Finset RailBridge PathPair
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {g : E → V × V} {a : Fin 4 → V}

/-- Four walks in two divisions suffice for the three boundary laws. -/
theorem shore_of_visits (hr : RegularShore g a) (ha : Function.Injective a)
    (h₆ : ∀ z : V → Bool, 2 ≤ (univ.filter fun i => z i).card →
      (∃ i, z i = false) → 6 ≤ outlet g a z)
    (h : ∀ k : Fin 4, k < 2 → ∀ s : Bool, ∃ L : Finset E,
      Fills g a (k,s) (fun b => (decide (b ∈ L)).toNat) ∧ L.card ≤ Fintype.card V) :
    Shore g a := by
  apply shore_of_pairs
  intro k hk s
  obtain ⟨L,hL,hn⟩ := h k hk s
  exact (short_visit hr ha h₆ (show k < 3 by omega) hL hn).starts

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {U D : I → Type} [∀ i, Fintype (D i)]
    {c : ∀ i, Fin 4 → U i} {G : ∀ i, D i → U i × U i}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

/-- A prescribed binary first walk suffices on the quotient. A child
can exchange the first and second rows when the walk visits it twice. -/
theorem Prescribes.substitute [Nontrivial I] {p : Pattern} {L : Finset B}
    (h : Prescribes (lower e) (Prod.fst ∘ u) p (fun b => (decide (b ∈ L)).toNat))
    (hu : Function.Bijective (pinList u e))
    (hs : ∀ i, ∀ t : Pattern, t.1 < 3 → Starts (G i) (c i) t) :
    Starts (CutParityLaw.join G c e) (locate c ∘ u) p := by
  obtain ⟨r,W,ht,h₀,_,hw⟩ := h (fun _ => false) (by simp [bit])
  obtain ⟨v,hv,hp,hb⟩ := row_pins hu (hw 0)
  choose q hq using fun i => even_pattern _ (hv i)
  refine h.join hu q ?_ ?_ (fun i => Or.inr ⟨inferInstance,hs i⟩)
  · intro j
    rw [hq,hp,ht]
    exact (show ∀ a b, mask a b (triple false 0) = a by decide) _ _
  intro b
  have hm : W 0 b % 2 = (decide (b ∈ L)).toNat := by
    rw [h₀]
    exact (show ∀ x : Bool, x.toNat % 2 = x.toNat by decide) _
  rw [hq,hq]
  exact ⟨(hb b).1.trans hm,(hb b).2.trans hm⟩

/-- The six-pair property is closed under this substitution. -/
theorem visit_block (hu : Function.Bijective (pinList u e))
    (hr : RegularShore (lower e) (Prod.fst ∘ u)) (ha : Function.Injective (Prod.fst ∘ u))
    (h₆ : ∀ z : I → Bool, 2 ≤ (univ.filter fun i => z i).card →
      (∃ i, z i = false) → 6 ≤ outlet (lower e) (Prod.fst ∘ u) z)
    (h : ∀ p : Pattern, p.1 < 3 → ∃ L : Finset B,
      Fills (lower e) (Prod.fst ∘ u) p (fun b => (decide (b ∈ L)).toNat) ∧
      L.card ≤ Fintype.card I)
    (hs : ∀ i, ∀ t : Pattern, t.1 < 3 → Starts (G i) (c i) t) :
    ∀ p : Pattern, p.1 < 3 → Starts (CutParityLaw.join G c e) (locate c ∘ u) p := by
  haveI : Nontrivial I := ⟨_,_,ha.ne (by decide : (0 : Fin 4) ≠ 1)⟩
  intro p hp
  obtain ⟨L,hL,hn⟩ := h p hp
  exact (short_visit hr ha h₆ hp hL hn).substitute hu hs

#print axioms shore_of_visits
#print axioms Prescribes.substitute
#print axioms visit_block

end
end CutParityLaw.Six
