import SixBlocks.Pinch

/-!
# Different repairs at a new city

Carry each old repair to both halves. Some rows still miss the new city.
Assign each such row a different half of an edge without an old repair.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V D K : Type} [Fintype V] [Fintype D] [Fintype K]
    {g : D ⊕ K × Bool → V × V} {n : ℕ} {p : Fin n → D ⊕ K × Bool → Bool}
    {Z : Fin n × Bool → Finset (D ⊕ K × Bool)}
variable [DecidableEq D] [DecidableEq K] {A : K → Finset (Bool × Bool)}

def missed (p : Fin n → D ⊕ K × Bool → Bool)
    (Z : Fin n × Bool → Finset (D ⊕ K × Bool)) (i : K) :=
  univ.filter fun j => ∀ t, Sum.inr (i,t) ∉ color (p j.1) j.2 ∪ Z j

omit [Fintype V] in
theorem missed_le (p : Fin n → D ⊕ K × Bool → Bool)
    (Z : Fin n × Bool → Finset (D ⊕ K × Bool)) (i : K) :
    (missed p Z i).card ≤ (univ.filter fun j => p j (.inr (i,false)) = p j (.inr (i,true))).card := by
  have h {j} (hj : j ∈ missed p Z i) (t : Bool) : p j.1 (.inr (i,t)) ≠ j.2 := by
    intro he
    exact (mem_filter.mp hj).2 t (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩))
  have hb : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
  apply card_le_card_of_injOn Prod.fst
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,hb _ _ _ (h hj false) (h hj true)⟩
  rintro ⟨j,b⟩ hj ⟨k,c⟩ hk he
  change j = k at he
  subst k
  exact Prod.ext rfl (hb b c _ (h hj false).symm (h hk false).symm)

def halves (Z : Fin n × Bool → Finset (D ⊕ K × Bool))
    (a : ∀ i, ↥(missed p Z i) ↪ ↥(A i)) (j : Fin n × Bool) :
    Finset (D ⊕ (K × Bool) × Bool) := by
  classical
  exact univ.filter fun e => match e with
    | .inl u => Sum.inl u ∈ Z j
    | .inr ((i,t),s) => Sum.inr (i,t) ∈ Z j ∨ ∃ h : j ∈ missed p Z i, (a i ⟨j,h⟩).val = (t,s)

omit [Fintype V] in
theorem halves_connected (a : ∀ i, ↥(missed p Z i) ↪ ↥(A i)) (j : Fin n × Bool)
    (ho : Connected g (color (p j.1) j.2 ∪ Z j)) :
    Connected (pinch g) (color (strands (p j.1)) j.2 ∪ halves Z a j) := by
  classical
  intro f hf
  have hl (i : K) (t s : Bool) (h : Sum.inr (i,t) ∈ color (p j.1) j.2 ∪ Z j) :
      f (.inl (side (g (.inr (i,t))) s)) = f (.inr i) := by
    apply hf (.inr ((i,t),s))
    rcases mem_union.mp h with h'|h'
    · exact mem_union_left _ (by simpa [color,strands] using h')
    exact mem_union_right _ (by simp [halves,h'])
  have hv : ∀ v w, f (.inl v) = f (.inl w) := by
    apply ho (fun v => f (.inl v))
    rintro (u|⟨i,t⟩) h
    · apply hf (.inl u)
      simpa [color,strands,halves] using h
    exact (hl i t false h).trans (hl i t true h).symm
  have hj (i : K) : ∃ v, f (.inl v) = f (.inr i) := by
    by_cases h : ∃ t, Sum.inr (i,t) ∈ color (p j.1) j.2 ∪ Z j
    · obtain ⟨t,ht⟩ := h
      exact ⟨_,hl i t false ht⟩
    have hm : j ∈ missed p Z i := mem_filter.mpr ⟨mem_univ _,not_exists.mp h⟩
    let u := (a i ⟨j,hm⟩).val
    refine ⟨_,hf (.inr ((i,u.1),u.2)) (mem_union_right _ ?_)⟩
    exact mem_filter.mpr ⟨mem_univ _,Or.inr ⟨hm,rfl⟩⟩
  have hall (v : V ⊕ K) : ∃ w, f (.inl w) = f v := by
    cases v with
    | inl v => exact ⟨v,rfl⟩
    | inr i => exact hj i
  intro u v
  obtain ⟨w,hw⟩ := hall u
  obtain ⟨z,hz⟩ := hall v
  exact hw.symm.trans ((hv w z).trans hz)

#print axioms missed_le
#print axioms halves_connected

omit [Fintype V] in
theorem halves_counts (a : ∀ i, ↥(missed p Z i) ↪ ↥(A i))
    (ha : ∀ i t s, (t,s) ∈ A i → copies Z (.inr (i,t)) = 0) :
    (∀ e, copies (halves Z a) (.inl e) = copies Z (.inl e)) ∧
    (∀ i t s, (t,s) ∉ A i → copies (halves Z a) (.inr ((i,t),s)) = copies Z (.inr (i,t))) ∧
    ∀ i t s, (t,s) ∈ A i → copies (halves Z a) (.inr ((i,t),s)) ≤ 1 := by
  classical
  refine ⟨fun _ => by simp [copies,halves],?_,?_⟩
  · intro i t s h
    have hn (j) (hj : j ∈ missed p Z i) : (a i ⟨j,hj⟩).val ≠ (t,s) :=
      fun he => h (he ▸ (a i ⟨j,hj⟩).property)
    simp [copies,halves,hn]
  intro i t s h
  have hz := ha i t s h
  rw [copies,← card_filter,card_eq_zero,filter_eq_empty_iff] at hz
  have hm (j) (hj : (.inr ((i,t),s) : D ⊕ (K × Bool) × Bool) ∈ halves Z a j) :
      ∃ h : j ∈ missed p Z i, (a i ⟨j,h⟩).val = (t,s) := by
    simp only [halves,mem_filter,mem_univ,true_and] at hj
    exact hj.resolve_left (hz (mem_univ j))
  rw [copies,← card_filter]
  refine card_le_one.mpr fun j hj k hk => ?_
  obtain ⟨hj,h₁⟩ := hm j (mem_filter.mp hj).2
  obtain ⟨hk,h₂⟩ := hm k (mem_filter.mp hk).2
  exact congrArg Subtype.val ((a i).injective (Subtype.ext (h₁.trans h₂.symm)))

omit [Fintype V] in
/-- Use a different available half for each row that misses the new city.
On all other halves, keep exactly the old repair count. -/
theorem Repaired.pinch (h : Repaired g p Z) (A : K → Finset (Bool × Bool))
    (ha : ∀ i t s, (t,s) ∈ A i → copies Z (.inr (i,t)) = 0)
    (hm : ∀ i, (missed p Z i).card ≤ (A i).card) :
    ∃ Y, Repaired (SixBlock.pinch g) (fun j => strands (p j)) Y ∧
      (∀ e, copies Y (.inl e) = copies Z (.inl e)) ∧
      ∀ i t s, (t,s) ∉ A i → copies Y (.inr ((i,t),s)) = copies Z (.inr (i,t)) := by
  have he (i) : Nonempty (↥(missed p Z i) ↪ ↥(A i)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hm i
  let a i := Classical.choice (he i)
  obtain ⟨hu,hv,hw⟩ := halves_counts a ha
  refine ⟨halves Z a,⟨fun j b => pinch_even (h.even j b),
    fun j => halves_connected a j (h.connected j),?_⟩,hu,hv⟩
  rintro (e|⟨⟨i,t⟩,s⟩)
  · exact (hu e).le.trans (h.once _)
  by_cases hm : (t,s) ∈ A i
  · exact hw i t s hm
  exact (hv i t s hm).le.trans (h.once _)

#print axioms halves_counts
#print axioms Repaired.pinch

end
end RailBridge.SixBlock
