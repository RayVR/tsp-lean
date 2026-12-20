import CapGraph

/-!
# Parity on a cap and a singleton shore

Send each triangle vertex to the one vertex on the right.
Then the red edge on the first port cancels the two odd endpoints.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Port → V}
variable {W F : Type} [Fintype F] [Subsingleton W] [IsEmpty F]
    {h : F → W × W} {b : Port → W} [DecidableEq E] [DecidableEq F]

private theorem mate_ne_zero (j : Fin 3) : mate j ≠ (false, false) := by
  fin_cases j <;> decide

omit [Fintype F] [IsEmpty F] [DecidableEq F] in
/-- A response on the cap gives an even state on the junction when the right shore has one vertex. -/
theorem cap_parity {s H : Finset (E ⊕ Fin 3 ⊕ Fin 3)} {i : Fin 3}
    (hr : Response (cap g a) (ends (capPort a) i) false s H) :
    EvenState (junction g a h b) (combine s.toLeft ∅ (capEnds s)) := by
  intro f
  let w0 : W := b (false, false)
  let φ : V ⊕ Fin 3 → ZMod 2
    | .inl v => f (.inl v)
    | .inr _ => f (.inr w0)
  have hpar := hr.parity φ
  have hs : s = s.toLeft.disjSum (s.toRight.toLeft.disjSum s.toRight.toRight) := by
    ext (e | j | j) <;> simp
  rw [hs] at hpar
  simp only [ends, cap_mate, Bool.false_eq_true, ↓reduceIte] at hpar
  simp [cap, capPort, φ, CharTwo.add_self_eq_zero] at hpar
  have hn : (false, false) ∉ s.toRight.toLeft.image mate := by
    simp [mate_ne_zero]
  rw [sum_combine, sum_empty, add_zero, capEnds, sum_insert hn,
    sum_image (fun _ _ _ _ he => mate_injective he)]
  simp only [junction]
  have hb : ∀ p : Port, b p = w0 := fun p => Subsingleton.elim (b p) w0
  simp only [hb]
  rw [add_left_comm, hpar]
  exact CharTwo.add_self_eq_zero _

#print axioms cap_parity

end RailBridge.TwoPort

/-!
# Connectivity on the junction from the cap graph

Send each triangle vertex to `b (false, false)`.
This map moves red and blue connectivity from `cap g a` to `junction g a h b`.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Port → V}
variable {W F : Type} [Fintype F] [Subsingleton W] [IsEmpty F]
    {h : F → W × W} {b : Port → W} [DecidableEq E] [DecidableEq F]

omit [Fintype E] [Fintype F] [IsEmpty F] [DecidableEq E] [DecidableEq F] in
private theorem transfer_connected {X : Finset (E ⊕ Fin 3 ⊕ Fin 3)}
    {Y : Finset (E ⊕ F ⊕ Port)}
    (hX : Connected (cap g a) X)
    (hl : ∀ e, Sum.inl e ∈ X → Sum.inl e ∈ Y)
    (hm : ∀ j : Fin 3, Sum.inr (Sum.inl j) ∈ X → Sum.inr (Sum.inr (mate j)) ∈ Y) :
    Connected (junction g a h b) Y := by
  intro f hf x y
  let π : V ⊕ Fin 3 → V ⊕ W := Sum.elim Sum.inl fun _ => Sum.inr (b (false, false))
  have hconst : ∀ u v, f (π u) = f (π v) := by
    refine hX (f ∘ π) ?_
    rintro (e | j | j) he
    · exact hf (.inl e) (hl e he)
    · simpa [π, cap, junction, Subsingleton.elim (b (mate j)) (b (false, false))] using
        hf (.inr (.inr (mate j))) (hm j he)
    · rfl
  let lift : V ⊕ W → V ⊕ Fin 3 := Sum.elim Sum.inl fun _ => Sum.inr 0
  have hπ : ∀ z, π (lift z) = z := by
    rintro (v | w)
    · rfl
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  simpa [hπ] using hconst (lift x) (lift y)

omit [IsEmpty F] in
theorem cap_connect {s H : Finset (E ⊕ Fin 3 ⊕ Fin 3)} {i : Fin 3}
    (hr : Response (cap g a) (ends (capPort a) i) false s H) :
    let S := combine s.toLeft (∅ : Finset F) (capEnds s)
    let K := combine H.toLeft (∅ : Finset F) (H.toRight.toLeft.image mate)
    Connected (junction g a h b) (S ∪ K) ∧ Connected (junction g a h b) (Sᶜ ∪ K) := by
  dsimp only
  have hK (j : Fin 3) (hj : Sum.inr (Sum.inl j) ∈ H) :
      Sum.inr (Sum.inr (mate j)) ∈
        combine H.toLeft (∅ : Finset F) (H.toRight.toLeft.image mate) := by
    simp only [combine, inr_mem_disjSum, mem_image, mem_toLeft, mem_toRight]
    exact ⟨j, hj, rfl⟩
  refine ⟨transfer_connected hr.red (fun e he => by simpa [combine] using he) fun j hj => ?_,
    transfer_connected hr.blue (fun e he => by simpa [combine] using he) fun j hj => ?_⟩
  · rcases mem_union.mp hj with hj | hj
    · exact mem_union_left _ (by simpa [combine, cap_ends_mem] using hj)
    · exact mem_union_right _ (hK j hj)
  · rcases mem_union.mp hj with hj | hj
    · exact mem_union_left _ (by simpa [combine, cap_ends_mem] using hj)
    · exact mem_union_right _ (hK j hj)

#print axioms cap_connect

end RailBridge.TwoPort

/-!
# Edge prices on a capped shore

Each moved port edge keeps its price on the new edge at the triangle vertex.
Each edge of the triangle has price zero.
-/

namespace RailBridge.TwoPort
open Finset

variable {E F : Type}

def capPrice (w : E ⊕ F ⊕ Port → ℝ) : E ⊕ Fin 3 ⊕ Fin 3 → ℝ
  | .inl e => w (.inl e)
  | .inr (.inl i) => w (.inr (.inr (mate i)))
  | .inr (.inr _) => 0

theorem cap_sum [Fintype E] [Fintype F] [IsEmpty F] (w : E ⊕ F ⊕ Port → ℝ) :
    (∑ e, capPrice w e) + w (.inr (.inr (false, false))) = ∑ e, w e := by
  simp only [Fintype.sum_sum_type, capPrice, Fin.sum_univ_three, mate, sum_const_zero, add_zero,
    Fintype.sum_empty, zero_add, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem cap_cost (w : E ⊕ F ⊕ Port → ℝ) (H : Finset (E ⊕ Fin 3 ⊕ Fin 3)) :
    (∑ e ∈ combine H.toLeft (∅ : Finset F) (H.toRight.toLeft.image mate), w e) =
      ∑ e ∈ H, capPrice w e := by
  rw [sum_combine, sum_empty, add_zero, sum_image (fun _ _ _ _ h => mate_injective h)]
  have h1 : H.toLeft.disjSum H.toRight = H := toLeft_disjSum_toRight
  have h2 : H.toRight.toLeft.disjSum H.toRight.toRight = H.toRight := toLeft_disjSum_toRight
  conv_rhs => rw [← h1, ← h2]
  simp [capPrice]

#print axioms cap_sum
#print axioms cap_cost

end RailBridge.TwoPort
