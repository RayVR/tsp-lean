import PathMix

/-!
# Change a path decomposition with its exterior pins fixed

Both new trees preserve the old boundary. Each has a pin
at each child. Thus the new division at each child consists
of two pairs. At least one child changes its division.
-/

namespace CutParityLaw.PathPair

open Finset RailBridge Bundle
noncomputable section

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

theorem tree_sizes (A : PathPair u e) (hu : Function.Bijective (pinList u e)) :
    A.edges.card + 1 = Fintype.card I ∧ A.edgesᶜ.card + 1 = Fintype.card I := by
  have h (S : Finset B) (hc : Connected (lower e) S) :
      Fintype.card I - 1 ≤ S.card := by
    have ht := connected_rank (S := ∅) (F := S) (ends := lower e)
      (by simpa using hc) id (by simp)
    simpa using ht
  have he := Fintype.card_congr (Equiv.ofBijective _ hu)
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin] at he
  have := card_add_card_compl A.edges
  have hl := h _ A.connected
  have hr := h _ A.other
  omega

omit [Fintype B] [DecidableEq B] in
private theorem touches (hn : 2 ≤ Fintype.card I) {S : Finset B}
    (h : Connected (lower e) S) (i : I) :
    ∃ b ∈ S, (e b).1.1 = i ∨ (e b).2.1 = i := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨k,hk⟩ := exists_ne i
  by_contra! he
  have hc := h (fun v => decide (v = i)) (fun b hb => by
    simp [lower,(he b hb).1,(he b hb).2]) i k
  simp [hk] at hc

theorem even_sum (A : PathPair u e) (hu : Function.Bijective (pinList u e)) (i : I) :
    outside u (parity A.root) i + hit (lower e) A.edges i = 0 := by
  rw [← pin_sum hu _ _ (fun v => parity (A.child v)) A.pins (fun b => by
    exact ⟨Bool.eq_iff_iff.mpr (by simpa using (A.ends b).1),
      Bool.eq_iff_iff.mpr (by simpa using (A.ends b).2)⟩)]
  have h : ∀ p : Pattern, (∑ j, bit (parity p j)) = 0 := by
    intro p
    rw [Fin.sum_univ_four]
    decide +revert
  exact h _

/-- Recover the pairs at the children from a partition into two
connected sets with the correct boundary. -/
theorem of_bits (hu : Function.Bijective (pinList u e)) (hn : 2 ≤ Fintype.card I)
    (r : Pattern) (hr : r.1 < 3) {T : Finset B}
    (ha : Connected (lower e) T) (hb : Connected (lower e) Tᶜ) (c : I → Fin 4 → Bool)
    (hc : ∀ j, c (u j).1 (u j).2 = parity r j)
    (he : ∀ b, c (e b).1.1 (e b).1.2 = decide (b ∈ T) ∧
      c (e b).2.1 (e b).2.2 = decide (b ∈ T))
    (hz : ∀ i, outside u (parity r) i + hit (lower e) T i = 0) :
    ∃ D : PathPair u e, D.root = r ∧ ∀ i, parity (D.child i) = c i := by
  have hpair (i) : ∃ p : Pattern, p.1 < 3 ∧ parity p = c i := by
    apply pair_pattern
    · rw [pin_sum hu _ _ _ hc he,hz]
    · obtain ⟨b,ht,h | h⟩ := touches hn ha i
      · exact ⟨(e b).1.2,by rw [← h,(he b).1]; simp [ht]⟩
      exact ⟨(e b).2.2,by rw [← h,(he b).2]; simp [ht]⟩
    obtain ⟨b,ht,h | h⟩ := touches hn hb i
    · exact ⟨(e b).1.2,by rw [← h,(he b).1]; simp [mem_compl.mp ht]⟩
    exact ⟨(e b).2.2,by rw [← h,(he b).2]; simp [mem_compl.mp ht]⟩
  choose p hp hp' using hpair
  exact ⟨⟨r,p,T,hr,hp,fun j => by rw [hp',hc],fun b => by
    simp [hp',(he b).1,(he b).2],ha,hb⟩,rfl,hp'⟩

/-- Some child changes its division while the root keeps its pair. -/
theorem switch (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (hn : 2 ≤ Fintype.card I) :
    ∃ D : PathPair u e, D.root = A.root ∧ ∃ i, (D.child i).1 ≠ (A.child i).1 := by
  haveI : Nonempty I := ⟨(u 0).1⟩
  obtain ⟨hL,hR⟩ := A.tree_sizes hu
  obtain ⟨T,ha,hb,hd,hz⟩ := exchanged A.connected A.other hL hR hn
  have h₁ : T ∩ A.edgesᶜ = T \ (A.edges ∩ T) := by ext; simp
  have h₂ : A.edges \ T = A.edges \ (A.edges ∩ T) := by ext; simp
  have hhit (i) : hit (lower e) T i = hit (lower e) A.edges i := by
    have h := hd i
    rw [h₁,h₂,hit_sdiff _ inter_subset_right,hit_sdiff _ inter_subset_left] at h
    exact add_left_cancel h
  obtain ⟨c,hc,he⟩ := assign hu (parity A.root) T
  obtain ⟨D,hD,hp'⟩ := of_bits hu hn A.root A.pair ha hb c hc he
    (fun i => by rw [hhit,A.even_sum hu])
  refine ⟨D,hD,?_⟩
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hz
  refine ⟨w,?_⟩
  intro heq
  have hturn : turn (A.child w) (parity (D.child w)) = 0 := by
    have h : ∀ d f : Pattern, f.1 = d.1 → turn d (parity f) = 0 := by
      intro d f
      unfold turn
      rw [Fin.sum_univ_four]
      decide +revert
    exact h _ _ heq
  rw [hp',A.turn_sum hu _ _ c hc he] at hturn
  simp only [Bool.and_self] at hturn
  apply hw
  rw [h₂,hit_sdiff _ inter_subset_left]
  have hh := A.even_sum hu w
  exact (show ∀ a b c : ZMod 2, a + b = 0 → a + c = 0 → b + c = 0 by decide)
    _ _ _ hturn hh

#print axioms switch

end
end CutParityLaw.PathPair
