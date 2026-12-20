import FourPort

/-!
# Add a two-terminal piece to a four-port shore

Two bridge edges connect the left shore to the right piece.
The left shore has four ports, and the right piece has two terminals.
-/

namespace RailBridge.TwoPort
open Finset
variable {V E : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Port → V} {B : Finset E}
variable {W F : Type} [Fintype F] [DecidableEq F]
    {h : F → W × W} {b : Bool → W} {C : Finset F}

def extend (g : E → V × V) (a : Port → V) (h : F → W × W) (b : Bool → W) :
    E ⊕ F ⊕ Bool → (V ⊕ W) × (V ⊕ W)
  | .inl e => (.inl (g e).1, .inl (g e).2)
  | .inr (.inl e) => (.inr (h e).1, .inr (h e).2)
  | .inr (.inr t) => (.inl (a (false,t)), .inr (b false))

def outside (a : Port → V) (b : Bool → W) (p : Port) : V ⊕ W :=
  if p.1 then .inl (a p) else .inr (b true)

omit [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
private theorem extend_sum {M : Type} [AddCommMonoid M]
    (XL : Finset E) (XR : Finset F) (XB : Finset Bool) (φ : E ⊕ F ⊕ Bool → M) :
    (∑ e ∈ XL.disjSum (XR.disjSum XB), φ e) =
      (∑ e ∈ XL, φ (.inl e)) + (∑ e ∈ XR, φ (.inr (.inl e))) +
        ∑ s ∈ XB, φ (.inr (.inr s)) := by
  simp [add_assoc]

omit [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
private theorem extend_connected {X : Finset (E ⊕ F ⊕ Bool)} {XL : Finset E} {XR : Finset F}
    {k : Bool} (hL : Connected g XL) (hR : Connected h XR)
    (hsL : ∀ e ∈ XL, Sum.inl e ∈ X) (hsR : ∀ e ∈ XR, Sum.inr (Sum.inl e) ∈ X)
    (hk : Sum.inr (Sum.inr k) ∈ X) : Connected (extend g a h b) X := by
  intro f hf i j
  have hV := hL (f ∘ .inl) fun e he => hf (.inl e) (hsL e he)
  have hW := hR (f ∘ .inr) fun e he => hf (.inr (.inl e)) (hsR e he)
  have hVW : f (.inl (a (false, k))) = f (.inr (b false)) := hf (.inr (.inr k)) hk
  rcases i with u | u <;> rcases j with v | v
  · exact hV u v
  · exact (hV u _).trans (hVW.trans (hW _ v))
  · exact (hW u _).trans (hVW.symm.trans (hV _ v))
  · exact hW u v

/-- Connect a four-port shore and a two-terminal piece with two bridge edges. -/
theorem extend_piece (hg : FourPort g a B) (hh : Piece h b C) :
    FourPort (extend g a h b) (outside a b) (B.disjSum (C.disjSum univ)) := by
  constructor
  · intro f
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
    have hL := hg.total (f ∘ .inl)
    have hR := hh.even (f ∘ .inr)
    simp only [extend, outside, Function.comp_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, CharTwo.add_self_eq_zero, add_zero]
      at hL hR ⊢
    rw [hL, hR, zero_add]
    ring_nf
    simp [mul_two, CharTwo.add_self_eq_zero]
  · intro w hw
    obtain ⟨SL, HL, hL, hLcost⟩ := hg.price (fun e => w (.inl e)) fun e => hw (.inl e)
    obtain ⟨SR, HR, hR, hRcost⟩ :=
      hh.price (fun e => w (.inr (.inl e))) fun e => hw (.inr (.inl e))
    let p : Bool := if w (.inr (.inr false)) ≤ w (.inr (.inr true)) then false else true
    let SB : Fin 3 → Finset Bool := fun i => if i = 0 then univ else {false}
    let HB : Fin 3 → Finset Bool := fun i => if i = 0 then {p} else ∅
    let S : Fin 3 → Finset (E ⊕ F ⊕ Bool) :=
      fun i => (SL i).disjSum ((SR (decide (i = 0))).disjSum (SB i))
    let H : Fin 3 → Finset (E ⊕ F ⊕ Bool) :=
      fun i => (HL i).disjSum ((HR (decide (i = 0))).disjSum (HB i))
    refine ⟨S, H, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
    · refine extend_connected (k := false) (hL i).red (hR (decide (i = 0))).red
        (fun _ => by simp [S, H]) (fun _ => by simp [S, H]) ?_
      by_cases hi : i = 0 <;> simp [S, H, SB, hi]
    · refine extend_connected (k := if i = 0 then p else true)
        (hL i).blue (hR (decide (i = 0))).blue
        (fun _ => by simp [S, H]) (fun _ => by simp [S, H]) ?_
      by_cases hi : i = 0 <;> simp [S, H, SB, HB, hi]
    · intro f
      rw [extend_sum]
      have hLp := (hL i).parity (f ∘ .inl)
      have hRp := (hR (decide (i = 0))).parity (f ∘ .inr)
      by_cases hi : i = 0
      · subst hi
        simp only [SB, ↓reduceIte, Function.comp_apply, extend, ends, mate, outside,
          Fintype.sum_bool, Bool.false_eq_true, decide_true, CharTwo.add_self_eq_zero] at hLp hRp ⊢
        rw [hLp, hRp, add_zero]
        ring_nf
        simp [mul_two, CharTwo.add_self_eq_zero]
      · have hm : (mate i).1 = true := by fin_cases i <;> simp_all [mate]
        simp only [SB, hi, ↓reduceIte, Function.comp_apply, extend, ends, outside, hm,
          sum_singleton, Bool.false_eq_true, decide_false] at hLp hRp ⊢
        rw [hLp, hRp]
        ring_nf
        simp [mul_two, CharTwo.add_self_eq_zero]
    · simp only [Fin.sum_univ_three, H, extend_sum, HB, ↓reduceIte,
        Fin.reduceEq, sum_singleton, sum_empty, add_zero, decide_true, decide_false]
      have hp : 2 * w (.inr (.inr p)) ≤ w (.inr (.inr false)) + w (.inr (.inr true)) := by
        dsimp only [p]; split_ifs <;> linarith
      have hB : (∑ s ∈ (univ : Finset Bool), w (.inr (.inr s))) =
          w (.inr (.inr true)) + w (.inr (.inr false)) := Fintype.sum_bool _
      rw [Fin.sum_univ_three] at hLcost
      linarith

#print axioms extend_piece

end RailBridge.TwoPort
