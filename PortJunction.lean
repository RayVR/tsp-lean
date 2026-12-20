import FourPort

/-!
# Glue two shores across a cut of four edges

Select the same red pair on the two shores.
The three assignments have equal weight. Each connects the two colors across the cut.
No cut edge requires a repair. Two ports can have the same endpoint.
-/

namespace RailBridge.TwoPort
open Finset

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F}

def junction {P : Type} (g : E → V × V) (a : P → V) (h : F → W × W) (b : P → W) :
    E ⊕ F ⊕ P → (V ⊕ W) × (V ⊕ W)
  | .inl e => (.inl (g e).1, .inl (g e).2)
  | .inr (.inl e) => (.inr (h e).1, .inr (h e).2)
  | .inr (.inr p) => (.inl (a p), .inr (b p))

def combine {P : Type} (S : Finset E) (T : Finset F) (K : Finset P) : Finset (E ⊕ F ⊕ P) :=
  S.disjSum (T.disjSum K)

def cutSet (i : Fin 3) : Finset Port := {(false, false), mate i}

omit [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
theorem sum_combine {M : Type} [AddCommMonoid M]
    (S : Finset E) (T : Finset F) (K : Finset Port) (φ : E ⊕ F ⊕ Port → M) :
    ∑ e ∈ combine S T K, φ e =
      (∑ e ∈ S, φ (.inl e)) + (∑ e ∈ T, φ (.inr (.inl e))) + ∑ p ∈ K, φ (.inr (.inr p)) := by
  simp [combine, add_assoc]

omit [DecidableEq E] [DecidableEq F] in
private theorem combine_univ :
    combine (univ : Finset E) (univ : Finset F) (univ : Finset Port) = univ := by
  ext (e | e | p) <;> simp [combine]

omit [Fintype E] [Fintype F] in
theorem combine_union (S₁ S₂ : Finset E) (T₁ T₂ : Finset F)
    (K₁ K₂ : Finset Port) :
    combine S₁ T₁ K₁ ∪ combine S₂ T₂ K₂ = combine (S₁ ∪ S₂) (T₁ ∪ T₂) (K₁ ∪ K₂) := by
  ext (e | e | p) <;> simp [combine]

theorem combine_compl (S : Finset E) (T : Finset F) (K : Finset Port) :
    (combine S T K)ᶜ = combine Sᶜ Tᶜ Kᶜ := by
  ext (e | e | p) <;> simp [combine]

theorem combine_even {i : Fin 3} {S H₁ : Finset E} {T H₂ : Finset F}
    (hl : Response g (ends a i) false S H₁) (hr : Response h (ends b i) false T H₂) :
    EvenState (junction g a h b) (combine S T (cutSet i)) := by
  intro f
  have hn : (false, false) ≠ mate i := by fin_cases i <;> decide
  rw [sum_combine, cutSet, sum_pair hn]
  simp only [junction]
  rw [hl.parity (fun v => f (.inl v)), hr.parity (fun w => f (.inr w))]
  simp only [ends, Bool.false_eq_true, ↓reduceIte]
  have aux (x y z w : ZMod 2) : x + y + (z + w) + (x + z + (y + w)) = 0 := by
    rw [add_add_add_comm x z y w, CharTwo.add_self_eq_zero]
  exact aux _ _ _ _

omit [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
theorem combine_connected {X : Finset E} {Y : Finset F} {K : Finset Port}
    (hX : Connected g X) (hY : Connected h Y) (hK : K.Nonempty) :
    Connected (junction g a h b) (combine X Y K) := by
  intro f hf
  have hL : ∀ u v : V, f (.inl u) = f (.inl v) :=
    hX (fun v => f (.inl v)) fun e he => hf (.inl e) (by simp [combine, he])
  have hR : ∀ u v : W, f (.inr u) = f (.inr v) :=
    hY (fun w => f (.inr w)) fun e he => hf (.inr (.inl e)) (by simp [combine, he])
  obtain ⟨p, hp⟩ := hK
  have hbridge : f (.inl (a p)) = f (.inr (b p)) :=
    hf (.inr (.inr p)) (by simp [combine, hp])
  rintro (u | u) (v | v)
  · exact hL u v
  · exact (hL u (a p)).trans (hbridge.trans (hR (b p) v))
  · exact (hR u (b p)).trans (hbridge.symm.trans (hL (a p) v))
  · exact hR u v

omit [DecidableEq E] [DecidableEq F] in
theorem junction_even
    (hl : ∀ f : V → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = ∑ j, f (a j))
    (hr : ∀ f : W → ZMod 2, (∑ e, (f (h e).1 + f (h e).2)) = ∑ j, f (b j)) :
    EvenState (junction g a h b) univ := by
  intro f
  rw [← combine_univ, sum_combine]
  simp only [junction]
  rw [hl (fun v => f (.inl v)), hr (fun w => f (.inr w)), sum_add_distrib]
  exact CharTwo.add_self_eq_zero _

theorem junction_price (hl : FourPort g a B) (hr : FourPort h b C)
    (w : E ⊕ F ⊕ Port → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ s H, EvenState (junction g a h b) s ∧ Connected (junction g a h b) (s ∪ H) ∧
      Connected (junction g a h b) (sᶜ ∪ H) ∧
      (∀ p : Port, Sum.inr (Sum.inr p) ∉ H) ∧
      6 * (∑ e ∈ H, w e) ≤ (∑ e ∈ B, w (.inl e)) + ∑ e ∈ C, w (.inr (.inl e)) := by
  obtain ⟨Sl, Hl, hrl, hpl⟩ := hl.price (fun e => w (.inl e)) fun e => hw (.inl e)
  obtain ⟨Sr, Hr, hrr, hpr⟩ := hr.price (fun e => w (.inr (.inl e))) fun e => hw (.inr (.inl e))
  let cost (i : Fin 3) := (∑ e ∈ Hl i, w (.inl e)) + ∑ e ∈ Hr i, w (.inr (.inl e))
  obtain ⟨i, _, hmin⟩ := exists_min_image univ cost univ_nonempty
  refine ⟨combine (Sl i) (Sr i) (cutSet i), combine (Hl i) (Hr i) ∅,
    combine_even (hrl i) (hrr i), ?_, ?_, ?_, ?_⟩
  · rw [combine_union, union_empty]
    exact combine_connected (hrl i).red (hrr i).red ⟨(false, false), by simp [cutSet]⟩
  · rw [combine_compl, combine_union, union_empty]
    exact combine_connected (hrl i).blue (hrr i).blue (by fin_cases i <;> decide)
  · intro p
    simp [combine]
  · have hsum : (∑ _j : Fin 3, cost i) ≤ ∑ j, cost j := sum_le_sum hmin
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    dsimp only [cost] at hsum
    rw [sum_add_distrib] at hsum
    rw [sum_combine, sum_empty, add_zero]
    push_cast at hsum
    linarith

#print axioms junction_even
#print axioms junction_price

end RailBridge.TwoPort
