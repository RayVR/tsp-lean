import SixBlocks.Pins

/-!
# Disjoint repairs after insertion

Replace three edges by a block. Each old repair on a selected edge
moves to its two links. Each new repair uses a different internal edge.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V E W F : Type} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    {g : E ⊕ Fin 3 → V × V} {d : F → W × W} {t : Hub → W}
    {k m n : ℕ} {T : Fin m → Fin 3 → F} {p : Fin n → E ⊕ Fin 3 → Bool}
    {Z : Fin n × Bool → Finset (E ⊕ Fin 3)}

variable [DecidableEq E] [DecidableEq F]

def move (L : Finset (E ⊕ Fin 3)) (u : F) (y : F → Bool) (b : Bool) :
    Finset (E ⊕ Fin 3 × Bool ⊕ F) := by
  classical
  exact univ.filter (fun e => match e with
    | .inl i => Sum.inl i ∈ L
    | .inr (.inl (i,_)) => Sum.inr i ∈ L
    | .inr (.inr v) => u = v ∧ y u ≠ b)

variable {e : Fin n → F} {y : Fin n → F → Bool} {a : Order}

omit [Fintype V] [Fintype W] in
theorem move_connected (j : Fin n × Bool)
    (ho : Connected g (color (p j.1) j.2 ∪ Z j))
    (hi : Connected d (insert (e j.1) (color (y j.1) j.2)))
    (hm : PathSubtour.Nonconstant (ports p j.1)) :
    Connected (extend g d (pins t a))
      (color (extendRows p y j.1) j.2 ∪ move (Z j) (e j.1) (y j.1) j.2) := by
  intro f hf
  have hw : ∀ v w, f (.inr v) = f (.inr w) := by
    apply hi (fun v => f (.inr v))
    intro i h
    apply hf (.inr (.inr i))
    rcases mem_insert.mp h with rfl|h'
    · by_cases hh : y j.1 (e j.1) = j.2 <;> simp [move,color,extendRows,hh]
    exact mem_union_left _ (by simpa [color,extendRows] using h')
  have hl (i : Fin 3) (b : Bool) (h : Sum.inr i ∈ color (p j.1) j.2 ∪ Z j) :
      f (.inl (side (g (.inr i)) b)) = f (.inr (side (pins t a i) b)) := by
    apply hf (.inr (.inl (i,b)))
    simpa [color,extendRows,move] using h
  have hv : ∀ v w, f (.inl v) = f (.inl w) := by
    apply ho (fun v => f (.inl v))
    rintro (u|i) h
    · apply hf (.inl u)
      simpa [color,extendRows,move] using h
    exact (hl i false h).trans ((hw _ _).trans (hl i true h).symm)
  obtain ⟨u,v,huv⟩ := hm
  have hu : ports p j.1 u = j.2 ∨ ports p j.1 v = j.2 :=
    (by decide : ∀ x y z : Bool, x ≠ y → x = z ∨ y = z) _ _ _ huv
  obtain ⟨i,hi'⟩ : ∃ i, ports p j.1 i = j.2 := hu.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  have hvw (v w) : f (.inl v) = f (.inr w) :=
    (hv _ _).trans ((hl i false (mem_union_left _ (mem_filter.mpr
      ⟨mem_univ _,hi'⟩))).trans (hw _ _))
  rintro (v|v) (w|w)
  · exact hv _ _
  · exact hvw _ _
  · exact (hvw _ _).symm
  exact hw _ _

omit [Fintype V] [Fintype W] in
theorem move_counts (Z : Fin n × Bool → Finset (E ⊕ Fin 3)) (y : Fin n → F → Bool)
    (he : Function.Injective e) :
    let D (j : Fin n × Bool) := move (Z j) (e j.1) (y j.1) j.2
    (∀ u, copies D (.inl u) = copies Z (.inl u)) ∧
    (∀ i b, copies D (.inr (.inl (i,b))) = copies Z (.inr i)) ∧
    (∀ v, copies D (.inr (.inr v)) ≤ 1) ∧
    ∀ v, (∀ i, e i ≠ v) → copies D (.inr (.inr v)) = 0 := by
  intro D
  refine ⟨fun _ => by simp [D,copies,move],fun _ _ => by simp [D,copies,move],?_,
    fun v hv => by simp [D,copies,move,hv]⟩
  intro v
  rw [copies,← card_filter]
  refine card_le_one.mpr ?_
  rintro ⟨i,b⟩ hi ⟨j,c⟩ hj
  simp only [D,move,mem_filter,mem_univ,true_and] at hi hj
  have hij := he (hi.1.trans hj.1.symm)
  subst j
  exact Prod.ext rfl ((by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ hi.2 hj.2)

#print axioms move_connected
#print axioms move_counts

omit [Fintype V] [Fintype W] in
/-- Replace three mixed edges. The number of pairs stays fixed.
Each triple of the block and each of the two triples of links
can serve as the next set of selected edges. -/
theorem Repaired.insert (h : Repaired g p Z)
    (hm : ∀ j, PathSubtour.Nonconstant (ports p j))
    (hc : Choices d t k T) (a : Order)
    (P : Finset F) (hk : n + P.card ≤ k) :
    ∃ y D, Repaired (extend g d (pins t a)) (extendRows p y) D ∧
      (∀ j i, PathSubtour.Nonconstant (y j ∘ T i)) ∧
      (∀ b j, PathSubtour.Nonconstant
        (fun i => extendRows p y j (.inr (.inl (i,b))))) ∧
      (∀ u, copies D (.inl u) = copies Z (.inl u)) ∧
      (∀ i b, copies D (.inr (.inl (i,b))) = copies Z (.inr i)) ∧
      ∀ u ∈ P, copies D (.inr (.inr u)) = 0 := by
  obtain ⟨y,e,he,hP,hT,hy⟩ := hc.assign P hk
    (fun j => requestAt a (ports p j)) (fun j => prescribe a (hm j))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := move_counts Z y he
  let D (j : Fin n × Bool) := move (Z j) (e j.1) (y j.1) j.2
  refine ⟨y,D,⟨fun j b => join_even (h.even j b) (hy j b).1,
    fun j => move_connected j (h.connected j) (hy j.1 j.2).2 (hm j.1),?_⟩,hT,
    fun _ => hm,h₁,h₂,fun u hu => h₄ _ (fun i hi => hP i (hi.symm ▸ hu))⟩
  rintro (u|⟨i,b⟩|v)
  · exact (h₁ u).le.trans (h.once _)
  · exact (h₂ i b).le.trans (h.once _)
  exact h₃ v

#print axioms Repaired.insert

end
end RailBridge.SixBlock
