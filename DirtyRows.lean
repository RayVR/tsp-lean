import VariableGraph

/-!
# Equations for a set of vertices

Each vertex of a variable block connects to a maximum of 16 equations.
Each vertex of a selector block connects to one equation.
Each clause vertex connects to one equation.
-/

namespace XorTour
open XorExpansion Node Finset

variable {n : ℕ}

def CleanBlock (D : Finset (Node n)) (v : Block n) : Prop :=
  (∀ t, terminal v t ∉ D) ∧ (∀ k, guardNode v k ∉ D) ∧
    (∀ j, left (v,j) ∉ D) ∧ (∀ j, right (v,j) ∉ D)

def CleanRow (P : Ports n) (b : Eqn n → Bool) (D : Finset (Node n)) (i : Eqn n) : Prop :=
  (∀ q, clause (i,q) ∉ D) ∧ (∀ q w, Attach P b w (i,q) → CleanBlock D w.1)

private def blockRows (P : Ports n) : Block n → Finset (Eqn n)
  | .inl v => univ.image fun a : Fin 16 => (a, (P (v.1,a)).symm v.2)
  | .inr (i,_) => {i}

private theorem blockRows_card_le (P : Ports n) (v : Block n) :
    (blockRows P v).card ≤ 16 := by
  rcases v with v | ⟨i,p⟩
  · exact card_image_le.trans (by simp)
  · simp [blockRows]

private def nodeRows (P : Ports n) : Node n → Finset (Eqn n)
  | terminal v _ => blockRows P v
  | guardNode v _ => blockRows P v
  | left (v,_) => blockRows P v
  | right (v,_) => blockRows P v
  | clause (i,_) => {i}

private theorem nodeRows_card_le (P : Ports n) (x : Node n) :
    (nodeRows P x).card ≤ 16 := by
  cases x with
  | clause q => simp [nodeRows]
  | _ => exact blockRows_card_le P _

private theorem mem_blockRows_of_attach (P : Ports n) (b : Eqn n → Bool)
    {w : Cell n} {q : Clause n} (h : Attach P b w q) :
    q.1 ∈ blockRows P w.1 := by
  rcases w with ⟨v | ⟨j,p⟩, a⟩
  · obtain ⟨t, _, rfl, _⟩ := h
    refine mem_image.mpr ⟨q.1.1, mem_univ _, ?_⟩
    simp [port]
  · obtain ⟨rfl, _, _⟩ := h
    exact mem_singleton_self _

/-- Each dirty vertex occurs in at most sixteen equations. -/
theorem dirty_rows (P : Ports n) (b : Eqn n → Bool) (D : Finset (Node n)) :
    ∃ S : Finset (Eqn n), S.card ≤ 16*D.card ∧ ∀ i ∉ S, CleanRow P b D i := by
  refine ⟨D.biUnion (nodeRows P), ?_, ?_⟩
  · calc (D.biUnion (nodeRows P)).card
      _ ≤ ∑ x ∈ D, (nodeRows P x).card := card_biUnion_le
      _ ≤ ∑ _ ∈ D, 16 := sum_le_sum fun x _ => nodeRows_card_le P x
      _ = 16*D.card := by simp [mul_comm]
  · intro i hi
    refine ⟨?_, ?_⟩
    · intro q hq
      exact hi (mem_biUnion.mpr ⟨clause (i,q), hq, mem_singleton_self i⟩)
    · intro q w hw
      have hmem : i ∈ blockRows P w.1 := mem_blockRows_of_attach P b hw
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t ht
        exact hi (mem_biUnion.mpr ⟨terminal w.1 t, ht, hmem⟩)
      · intro k hk
        exact hi (mem_biUnion.mpr ⟨guardNode w.1 k, hk, hmem⟩)
      · intro j hj
        exact hi (mem_biUnion.mpr ⟨left (w.1,j), hj, hmem⟩)
      · intro j hj
        exact hi (mem_biUnion.mpr ⟨right (w.1,j), hj, hmem⟩)

#print axioms dirty_rows

end XorTour
