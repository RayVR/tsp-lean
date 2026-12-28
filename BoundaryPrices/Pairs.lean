import BoundaryPrices.Trace

/-!
# Parity and the three possible splits of four active ends
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {u : V} {S : Finset V} {Y W Z A T L : Finset E} {p : E}

open scoped symmDiff

/-- Original edges alone impose parity, even if a repair joins components. -/
theorem Trace.even_own [Fintype V] {X : Finset E} (ht : Trace g u S Y A p T)
    (hu : u ∉ S) (hx : ∀ U ⊆ S, Even (X ∩ border g U).card) (hy : X ⊆ Y) (ha : X ∩ border g S ⊆ A) :
    Even (T ∩ (X ∩ border g S)).card := by
  obtain ⟨_,_,f,hf,h⟩ := ht
  let U := S.filter fun i => f i
  have hn : ∀ v ∈ S, v ≠ u := by rintro _ h' rfl; exact hu h'
  have heq : T ∩ (X ∩ border g S) = X ∩ border g U := by
    ext e
    by_cases x : e ∈ X
    · have hz (hb : e ∈ border g S) : e ∈ T ↔ f (port g S e) = true :=
        h e (ha (mem_inter.mpr ⟨x,hb⟩))
      by_cases a : (g e).1 ∈ S <;> by_cases b : (g e).2 ∈ S
      · simp [a,b,U,hf e (hy x) a b (hn _ a) (hn _ b)]
      · rw [mem_inter,hz (by simp [a,b])]
        simp [x,a,b,U,port]
      · rw [mem_inter,hz (by simp [a,b])]
        simp [x,a,b,U,port]
      · simp [a,b,U]
    · simp [x]
  rw [heq]
  exact hx U (filter_subset _ _)

omit [Fintype E] in
theorem Trace.erase_subset (ht : Trace g u S Y A p T) :
    T ⊆ A.erase p := by
  intro e he
  exact mem_erase.mpr ⟨fun h => ht.2.1 (h ▸ he),ht.1 he⟩

omit [Fintype E] in
theorem Trace.pair (ht : Trace g u S Y A p T) (hp : p ∈ A) (ha : A.card ≤ 4)
    (he : Even T.card) (hn : T ≠ ∅) : T.card = 2 := by
  have h := card_le_card ht.erase_subset
  rw [card_erase_of_mem hp] at h
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  obtain ⟨k,hk⟩ := he
  omega

omit [Fintype E] in
theorem pair_inter {D : Finset E} (hd : D.card ≤ 3) (ht : T ⊆ D) (hl : L ⊆ D)
    (ha : T.card = 2) (hb : L.card = 2) (hne : T ≠ L) : (T ∩ L).card = 1 := by
  have h := card_union_add_card_inter T L
  have hu := card_le_card (union_subset ht hl)
  have hv : (T ∩ L).card < 2 := by
    by_contra! hw
    have h1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := T) (s₂ := L)) (ha ▸ hw)
    have h2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := T) (s₂ := L)) (hb ▸ hw)
    exact hne (h1.symm.trans h2)
  omega

omit [Fintype E] in
/-- Parity leaves at most one nonempty trace. -/
theorem trace_unique (hp : p ∈ A) (ha : A.card ≤ 4)
    (he : ∀ T, Trace g u S Y A p T → Even T.card)
    (ht : Trace g u S Y A p T) (hl : Trace g u S Y A p L) (hn : T ≠ ∅) (hm : L ≠ ∅) :
    T = L := by
  by_contra hne
  have hd : (A.erase p).card ≤ 3 := by rw [card_erase_of_mem hp]; omega
  have hi := pair_inter hd ht.erase_subset hl.erase_subset
    (ht.pair hp ha (he _ ht) hn) (hl.pair hp ha (he _ hl) hm) hne
  have hv := he _ (ht.inter hl)
  rw [hi] at hv
  exact Nat.not_even_one hv

omit [Fintype E] in
/-- The third pair in a triple is the symmetric difference of the first two. -/
theorem third_pair {D : Finset E} (hd : D.card = 3) (ht : T ⊆ D) (hl : L ⊆ D)
    (hT : T.card = 2) (hL : L.card = 2) (hne : T ≠ L) :
    (T ∆ L).card = 2 ∧ T ∆ L ≠ T ∧ T ∆ L ≠ L := by
  have hi := pair_inter hd.le ht hl hT hL hne
  have hU := card_union_add_card_inter T L
  have hx : (T ∆ L).card = 2 := by
    rw [symmDiff_eq_sup_sdiff_inf,sup_eq_union,inf_eq_inter,card_sdiff
      (show T ∩ L ⊆ T ∪ L from inter_subset_left.trans subset_union_left)]
    omega
  have h1 : T ∆ L ≠ T := by
    intro h
    have he : L = ∅ := by simpa using congrArg (fun v => T ∆ v) h
    simp [he] at hL
  have h2 : T ∆ L ≠ L := by
    intro h
    have he : T = ∅ := by simpa using congrArg (fun v => v ∆ L) h
    simp [he] at hT
  exact ⟨hx,h1,h2⟩

omit [Fintype E] in
/-- Two distinct pairs force acceptance of all three as traces on four ports. -/
theorem trace_all_pairs (hp : p ∈ A) (ha : A.card = 4)
    (ht : Trace g u S Y A p T) (hl : Trace g u S Y A p L)
    (hT : T.card = 2) (hL : L.card = 2) (hne : T ≠ L) :
    ∀ B ⊆ A.erase p, B.card = 2 → Trace g u S Y A p B := by
  have hd : (A.erase p).card = 3 := by rw [card_erase_of_mem hp,ha]
  obtain ⟨hx,h1,h2⟩ := third_pair hd ht.erase_subset hl.erase_subset hT hL hne
  have heq : {T ∆ L,T,L} = (A.erase p).powersetCard 2 := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact mem_powersetCard.mpr ⟨(ht.xor hl).erase_subset,hx⟩
      · exact mem_powersetCard.mpr ⟨ht.erase_subset,hT⟩
      · exact mem_powersetCard.mpr ⟨hl.erase_subset,hL⟩
    · simp [card_powersetCard,hd,hne,h1,h2,Nat.choose]
  intro B hb hcard
  have hm := mem_powersetCard.mpr (And.intro hb hcard)
  rw [← heq,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact ht.xor hl
  · exact ht
  · exact hl

#print axioms trace_unique
#print axioms trace_all_pairs

end
end RailBridge.ShorePrice
