import BundleParity

/-!
# Twelve connected choices inside a bundle

The first coordinate specifies the changes of parity along both orders.
The two bits give the initial sides. For the first choice only, use
opposite bits. Each of the six exterior pairs then occurs twice.
-/

namespace RailBridge.Bundle

open Finset
noncomputable section
local notation "𝔽" => ZMod 2

abbrev Row := Fin 3 × Bool × Bool

/-- Initial side at one end of the bundle. -/
def start (i : Row) (s : Bool) : Bool :=
  if s then if i.1 = 0 then !i.2.1 else i.2.2 else i.2.1

/-- Final side at the same end. -/
def finish (i : Row) (s : Bool) : Bool :=
  if i.1 = 0 then start i s else !(start i s)

variable {V E : Type} [DecidableEq E]

private def part (S A : Finset E) (b : Bool) := if b then S \ A else A

private theorem cover {S A : Finset E} (h : A ⊆ S) :
    part S A true ∪ part S A false = S := by
  simp [part,sdiff_union_of_subset h]

private theorem inside {S A : Finset E} (h : A ⊆ S) (b : Bool) : part S A b ⊆ S := by
  cases b
  · exact h
  exact sdiff_subset

private def sides [Fintype E] (L : Finset E) (A B : Fin 3 → Finset E) (i : Row) :=
  part L (A i.1) (start i false) ∪ part Lᶜ (B i.1) (start i true)

private theorem side_counts [Fintype E] {L : Finset E} {A B : Fin 3 → Finset E}
    (ha : ∀ j, A j ⊆ L) (hb : ∀ j, B j ⊆ Lᶜ) (e : E) :
    copies (sides L A B) e = 6 := by
  have he (j : Fin 3) : (∑ b : Bool × Bool, if e ∈ sides L A B (j,b) then 1 else 0 : ℕ) = 2 := by
    rw [Fintype.sum_prod_type]
    by_cases h : e ∈ L
    · have hn : e ∉ B j := fun he => (mem_compl.mp (hb j he)) h
      by_cases h' : e ∈ A j <;> by_cases hj : j = 0 <;>
        simp only [Fintype.sum_bool,sides,start,part,mem_union,mem_sdiff,mem_compl] <;>
        simp [h,h',hn] <;> simp_all
    have hn : e ∉ A j := fun he => h (ha j he)
    by_cases h' : e ∈ B j <;> by_cases hj : j = 0 <;>
      simp only [Fintype.sum_bool,sides,start,part,mem_union,mem_sdiff,mem_compl] <;>
      simp [h,h',hn] <;> simp_all
  unfold copies
  rw [Fintype.sum_prod_type]
  simp_rw [he]
  simp

variable [Fintype E] [Fintype V] [DecidableEq V] [Nonempty V] {g : E → V × V}

omit [Nonempty V] in
private theorem half_choices {S A₀ : Finset E} (h : Connected g S)
    (a : V) {p : Fin 3 → V → 𝔽} (hp : ∀ j, j ≠ 0 → ∑ v, p j v = 1)
    (ha : A₀ ⊆ S) (he : ∀ v, hit g A₀ v = p 0 v) :
    ∃ A : Fin 3 → Finset E, A 0 = A₀ ∧ (∀ j, A j ⊆ S) ∧
      ∀ j b v, hit g (part S (A j) b) v = p j v +
        (if j ≠ 0 ∧ v = a then 1 else 0) + (if b then hit g S v else 0) := by
  have hq (j : Fin 3) : ∃ X ⊆ S, (j = 0 → X = A₀) ∧
      ∀ v, hit g X v = p j v + if j ≠ 0 ∧ v = a then 1 else 0 := by
    by_cases hj : j = 0
    · subst j
      exact ⟨A₀,ha,fun _ => rfl,fun v => by simp [he]⟩
    obtain ⟨X,hX,hZ⟩ := hit_boundary h a (fun v => p j v + if v = a then 1 else 0)
      (by simp [sum_add_distrib,hp j hj,CharTwo.add_self_eq_zero])
    exact ⟨X,hX,fun he => (hj he).elim,fun v => by simpa [hj] using hZ v⟩
  choose A hA h0 hhit using hq
  refine ⟨A,h0 0 rfl,hA,?_⟩
  intro j b v
  cases b <;> simp [part,hit_sdiff g (hA j),hhit]

/-- Both spanning orders can be arbitrary. Each edge is odd in six rows.
At most one of the twelve rows needs an extra pair of copies of that edge.
The vertices a and b are the last labels of the two orders. -/
theorem rows {L : Finset E} (hl : Connected g L) (hr : Connected g Lᶜ)
    (hs : L.card + 1 = Fintype.card V) (ht : Lᶜ.card + 1 = Fintype.card V)
    (a b : V) :
    ∃ (F D : Row → Finset E) (p : Fin 3 → V → 𝔽),
      (∀ i, Connected g (F i ∪ D i)) ∧
      (∀ e, copies F e = 6 ∧ copies D e ≤ 1) ∧
      (∀ v, (∑ j, if p j v = 1 then 1 else 0 : ℕ) = 2) ∧
      (∀ i v, hit g (F i ∩ L) v = p i.1 v + (if i.1 ≠ 0 ∧ v = a then 1 else 0) +
        (if start i false then hit g L v else 0)) ∧
      (∀ i v, hit g (F i ∩ Lᶜ) v = p i.1 v + (if i.1 ≠ 0 ∧ v = b then 1 else 0) +
        (if start i true then hit g Lᶜ v else 0)) := by
  obtain ⟨T,p,htl,htr,hy,hx,hp,hcnt⟩ := profiles hl hr hs ht
  obtain ⟨A,hA,ha,he⟩ := half_choices hl a hp sdiff_subset hx
  obtain ⟨B,hB,hb,hf⟩ := half_choices hr b hp inter_subset_right hy
  let F := sides L A B
  have hc (i : Bool × Bool) : Connected g (F (0,i)) := by
    have h : F (0,i) = if i.1 then T else Tᶜ := by
      ext e
      cases h : i.1 <;> simp [F,sides,part,start,hA,hB,h] <;> tauto
    rw [h]
    split <;> assumption
  have hd (j) (hj : j ≠ 0) : ∃ X Y : Bool → Finset E, X true ∪ X false = L ∧
      Y true ∪ Y false = Lᶜ ∧ ∀ i : Bool × Bool, F (j,i) = X i.1 ∪ Y i.2 := by
    refine ⟨_,_,cover (ha j),cover (hb j),?_⟩
    intro i
    simp [F,sides,start,hj]
  obtain ⟨D,hD,hu⟩ := pack hl hr hc hd
  refine ⟨F,D,p,hD,fun e => ⟨side_counts ha hb e,hu e⟩,hcnt,?_,?_⟩
  · intro i v
    have hh : F i ∩ L = part L (A i.1) (start i false) := by
      ext e
      have h₁ : e ∈ part L (A i.1) (start i false) → e ∈ L := fun h => inside (ha i.1) _ h
      have h₂ : e ∈ part Lᶜ (B i.1) (start i true) → e ∉ L :=
        fun h => mem_compl.mp (inside (hb i.1) _ h)
      simp only [F,sides,mem_inter,mem_union]
      tauto
    rw [hh,he]
  intro i v
  have hh : F i ∩ Lᶜ = part Lᶜ (B i.1) (start i true) := by
    ext e
    have h₁ : e ∈ part L (A i.1) (start i false) → e ∈ L := fun h => inside (ha i.1) _ h
    have h₂ : e ∈ part Lᶜ (B i.1) (start i true) → e ∉ L :=
      fun h => mem_compl.mp (inside (hb i.1) _ h)
    simp only [F,sides,mem_inter,mem_union,mem_compl]
    tauto
  rw [hh,hf]

#print axioms rows

end
end RailBridge.Bundle
