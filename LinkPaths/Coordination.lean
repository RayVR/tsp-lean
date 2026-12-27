import FiveMarks.Theorem

/-!
# Coordinate all groups after several replacements

Keep each pair of sets inside its own piece. The external
groups can then use edges from different pieces.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {E J B : Type} [Fintype B] {k : ℕ}
    {R : (E → Fin k) → Prop}
    {F : B → Type}
    {S : ∀ i, (F i → Fin k) → Prop} {T : (Sigma F ⊕ E → Fin k) → Prop}

/-- Give each piece private auxiliary vertices. External groups
can then use real edges from all the pieces. -/
theorem SlotRule.join (H : SlotRule R) (hs : ∀ i, SlotRule (S i))
    (h : ∀ z, R (z ∘ Sum.inr) →
      (∀ i, S i (fun e => z (.inl ⟨i,e⟩))) → T z) : SlotRule T := by
  classical
  obtain ⟨I,J,hJ,A,ha,hd,hR⟩ := H
  choose U K hK C hc he hS using hs
  letI : ∀ i, Fintype (K i) := hK
  let W := (Sigma F ⊕ E) ⊕ (Sigma K ⊕ J) × Fin k
  let old : E ⊕ J × Fin k → W := Sum.elim (fun e => .inl (.inr e))
    (fun u => .inr (.inr u.1,u.2))
  let localEdge (i : B) : F i ⊕ K i × Fin k → W :=
    Sum.elim (fun e => .inl (.inl ⟨i,e⟩)) (fun u => .inr (.inl ⟨i,u.1⟩,u.2))
  let L : Sigma U ⊕ I → Finset W
    | .inl ⟨i,j⟩ => (C i j).image (localEdge i)
    | .inr j => (A j).image old
  have hi : Function.Injective old := by
    rintro (x|⟨a,b⟩) (y|⟨c,d⟩) <;> simp [old,W]
  have hj (i) : Function.Injective (localEdge i) := by
    rintro (x|⟨a,b⟩) (y|⟨c,d⟩) <;> simp [localEdge,W]
  have hn (i) (x) (y) : localEdge i x ≠ old y := by cases x <;> cases y <;> simp [old,localEdge,W]
  refine ⟨Sigma U ⊕ I,Sigma K ⊕ J,inferInstance,L,?_,?_,?_⟩
  · rintro (⟨i,j⟩|j)
    · exact card_image_le.trans (hc i _)
    exact card_image_le.trans (ha _)
  · rintro (⟨i,j⟩|j) (⟨u,v⟩|v) e hu hv <;>
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu <;> obtain ⟨y,hy,hxy⟩ := mem_image.mp hv
    · have heq : u = i := by
        cases y <;> cases x <;> simp [localEdge,W] at hxy
        · exact hxy.1
        exact hxy.1.1
      subst u
      obtain rfl := hj i hxy
      rw [he i _ _ _ hx hy]
    · exact (hn _ _ _ hxy.symm).elim
    · exact (hn _ _ _ hxy).elim
    obtain rfl := hi hxy
    rw [hd _ _ _ hx hy]
  intro z hz ht
  refine h _ (hR (z ∘ old) ?_ (fun j => ht (.inr j))) ?_
  · exact fun j _ hu _ hv he => hi
      (hz (.inr j) (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) he)
  intro i
  refine hS i (z ∘ localEdge i) ?_ (fun j => ht (.inl ⟨i,j⟩))
  exact fun j _ hu _ hv hh => hj i
    (hz (.inl ⟨i,j⟩) (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) hh)

#print axioms SlotRule.join

variable [DecidableEq B] [∀ i, DecidableEq (F i)]
variable {V : B → Type} [∀ i, Fintype (F i)]
    {g : ∀ i, F i → V i × V i} {p : ∀ i, F i → Fin k}
    {M : ∀ i, Finset (F i)} {Z : J → Finset (Sigma F)}

/-- Choose all the labels in a finite family at once. -/
theorem SlotRule.family (hk : 0 < k) (localRule : ∀ i, SlotRule (S i))
    (hz : ∀ j, (Z j).card ≤ k)
    (hd : ∀ i j, ∀ e ∈ Z i, e ∈ Z j → i = j) :
    ∃ z : ∀ i, F i → Fin k, (∀ i, S i (z i)) ∧
      ∀ j, Set.InjOn (fun e : Sigma F => z e.1 e.2) (Z j) := by
  have h₀ : SlotRule (fun _ : Empty → Fin k => True) :=
    SlotRule.one (M := ∅) (by simp) (fun _ _ => trivial)
  have h : SlotRule (fun z : Sigma F ⊕ Empty → Fin k =>
      ∀ i, S i (fun e => z (.inl ⟨i,e⟩))) :=
    h₀.join (S := S) localRule (fun _ _ h => h)
  let U (j) : Finset (Sigma F ⊕ Empty) := (Z j).image Sum.inl
  have hu : ∀ i j, ∀ e ∈ U i, e ∈ U j → i = j := by
    intro i j e hi hj
    obtain ⟨u,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hy,h⟩ := mem_image.mp hj
    obtain rfl := Sum.inl.inj h
    exact hd _ _ _ hx hy
  obtain ⟨z,hz',hi⟩ := h.simultaneous hk (fun i => card_image_le.trans (hz i)) hu
  refine ⟨fun i e => z (.inl ⟨i,e⟩),hz',?_⟩
  intro j x hx y hy ht
  exact Sum.inl.inj (hi j (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ht)

/-- In each graph partition the edges into k connected spanning
classes. Select k+1 marks or less per graph. At k = 3 the limit
increases to five. One simultaneous choice of partitions gives
distinct colors in each group across the graphs. -/
theorem many_pieces (hk : 0 < k)
    (hp : ∀ i j, Connected (g i) (univ.filter fun e => p i e = j))
    (hm : ∀ i, (M i).card ≤ if k = 3 then 5 else k+1)
    (hz : ∀ j, (Z j).card ≤ k)
    (hd : ∀ i j, ∀ e ∈ Z i, e ∈ Z j → i = j)
    (hs : ∀ j, ∀ e ∈ Z j, e.2 ∈ M e.1) :
    ∃ q : ∀ i, F i → Fin k,
      (∀ i j, Connected (g i) (univ.filter fun e => q i e = j)) ∧
      ∀ j, Set.InjOn (fun e : Sigma F => q e.1 e.2) (Z j) := by
  let L i (z : F i → Fin k) := ∃ q : F i → Fin k,
    (∀ j, Connected (g i) (univ.filter fun e => q e = j)) ∧ ∀ e ∈ M i, q e = z e
  have localRule (i) : SlotRule (L i) := by
    by_cases h : k = 3
    · subst k
      exact FiveMarks.five (hp i) (by simpa using hm i)
    exact slot_connected (hp i) (by simpa [h] using hm i)
  obtain ⟨z,hz',hi⟩ := SlotRule.family hk localRule hz hd
  choose q hq he using hz'
  refine ⟨q,hq,?_⟩
  intro j x hx y hy ht
  apply hi j hx hy
  exact (he _ _ (hs _ _ hx)).symm.trans (ht.trans (he _ _ (hs _ _ hy)))

#print axioms many_pieces

end
end RailBridge.Precolor
