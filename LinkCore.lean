import FourPort

/-!
# Connect two shores with two edges

Each shore retains two outer ports, indexed by `(false,t)`.
The other two ports have new edges to the other shore.
-/

namespace RailBridge.TwoPort
open Finset

/-- A connected response for four blue ports and one for a specified choice of split.
For each excluded pairing the response uses one of the other two. -/
structure Flexible {V E : Type} [Fintype E] [DecidableEq E]
    (g : E → V × V) (a : Port → V) (B : Finset E) : Prop where
  total : ∀ f : V → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = ∑ p, f (a p)
  price : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) → ∀ k : Fin 3,
    ∃ i S H T J, i ≠ k ∧ Response g (ends a i) false S H ∧ Response g (ends a 0) true T J ∧
      2 * ((∑ e ∈ J, w e) + 2 * ∑ e ∈ H, w e) ≤ ∑ e ∈ B, w e

def link {V W E F : Type} (g : E → V × V) (a : Port → V) (h : F → W × W) (b : Port → W) :
    E ⊕ F ⊕ Bool → (V ⊕ W) × (V ⊕ W)
  | .inl e => (.inl (g e).1, .inl (g e).2)
  | .inr (.inl e) => (.inr (h e).1, .inr (h e).2)
  | .inr (.inr t) => (.inl (a (true,t)), .inr (b (true,t)))

def rim {V W : Type} (a : Port → V) (b : Port → W) : Port → V ⊕ W
  | (false,t) => .inl (a (false,t))
  | (true,t) => .inr (b (false,t))

def across (i j : Fin 3) : Fin 3 := if i = j then 1 else 2

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F}

omit [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
theorem link_sum {M : Type} [AddCommMonoid M] (S : Finset E) (T : Finset F)
    (K : Finset Bool) (w : E ⊕ F ⊕ Bool → M) :
    (∑ e ∈ S.disjSum (T.disjSum K), w e) =
      (∑ e ∈ S, w (.inl e)) + (∑ e ∈ T, w (.inr (.inl e))) + ∑ t ∈ K, w (.inr (.inr t)) := by
  simp [add_assoc]

omit [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
theorem link_connected {X : Finset (E ⊕ F ⊕ Bool)} {S : Finset E} {T : Finset F}
    {k : Bool} (hL : Connected g S) (hR : Connected h T)
    (hs : ∀ e ∈ S, Sum.inl e ∈ X) (ht : ∀ e ∈ T, Sum.inr (Sum.inl e) ∈ X)
    (hk : Sum.inr (Sum.inr k) ∈ X) : Connected (link g a h b) X := by
  intro f hf
  have h₁ := hL (fun v => f (.inl v)) fun e he => hf _ (hs e he)
  have h₂ := hR (fun w => f (.inr w)) fun e he => hf _ (ht e he)
  have hc : f (.inl (a (true,k))) = f (.inr (b (true,k))) := hf _ hk
  rintro (u|u) (v|v)
  · exact h₁ u v
  · exact (h₁ u _).trans (hc.trans (h₂ _ v))
  · exact (h₂ u _).trans (hc.symm.trans (h₁ _ v))
  · exact h₂ u v

omit [DecidableEq E] [DecidableEq F] in
theorem link_total
    (hl : ∀ f : V → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = ∑ p, f (a p))
    (hr : ∀ f : W → ZMod 2, (∑ e, (f (h e).1 + f (h e).2)) = ∑ p, f (b p))
    (f : V ⊕ W → ZMod 2) :
    (∑ e, (f (link g a h b e).1 + f (link g a h b e).2)) = ∑ p, f (rim a b p) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [link]
  rw [hl (fun v => f (.inl v)), hr (fun w => f (.inr w))]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, rim]
  ring_nf
  simp [mul_two, CharTwo.add_self_eq_zero, add_comm]

#print axioms link_total
#print axioms link_connected

end RailBridge.TwoPort

/-!
# Flexible four-port response from a two-port piece

A two-port piece gives a flexible response when the two ports at each end are equal.
-/

namespace RailBridge.TwoPort
open Finset
variable {V E : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Bool → V} {B : Finset E}

/-- A two-port piece is flexible when the two ports at each end are equal. -/
theorem Piece.flexible (hg : Piece g a B) : Flexible g (fun p => a p.1) B := by
  refine ⟨hg.four_port.total, fun w hw k => ?_⟩
  obtain ⟨S, H, hs, hprice⟩ := hg.price w hw
  refine ⟨if k = 1 then 2 else 1, S false, H false, S true, H true, ?_, ?_, ?_, hprice⟩
  · fin_cases k <;> decide
  · refine ⟨(hs false).red, (hs false).blue, fun f => ?_⟩
    rw [(hs false).parity]
    simp only [ends]
    split_ifs <;> rfl
  · exact ⟨(hs true).red, (hs true).blue, (hs true).parity⟩

#print axioms Piece.flexible

end RailBridge.TwoPort
