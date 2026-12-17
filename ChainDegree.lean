import ChainLocal
import ChainRows

/-!
A free endpoint on a terminal chain must connect to a free chain with two ends.
An endpoint on a chain with two ends can also connect to one of the three terminal chains.
These two cases give the two mass identities.
-/

namespace TerminalChains
open Finset ChainMass OddConditioning

variable {V : Type} [Fintype V] [DecidableEq V]
  {τ : V → V} {S : Finset (V × V)} {u v : V} {p : ℕ}

private theorem free_card_two (hτ : Function.Involutive τ) (hs : Valid τ S)
    {B : Finset V} (hb : B ∈ pairs τ S) : (free S B).card = 2 := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hb
  simpa [h2] using hs.free_add_tips hτ h1

private theorem free_card_one (hτ : Function.Involutive τ) (hs : Valid τ S)
    {B : Finset V} (hb : B ∈ parts τ S \ pairs τ S) : (free S B).card = 1 := by
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hb
  have hz : tips τ B ≠ ∅ := fun h => hn (mem_filter.mpr ⟨hp,h⟩)
  have h1 := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  obtain ⟨ha,he,_⟩ := hs.counts hτ B hp
  have := ha.card_pos
  omega

private theorem terminal_pair (hτ : Function.Involutive τ) (hs : Valid τ S)
    (hu : u ∉ covered S) (hv : v ∉ covered S)
    (hi : part τ S u ∉ pairs τ S) (hj : part τ S v ∈ pairs τ S) :
    sideMoment τ p (insert (u,v) S) =
      mass ((pairs τ S).erase (part τ S v)) len / coeff p 0 := by
  have hne : part τ S u ≠ part τ S v := fun h => hi (h.symm ▸ hj)
  have h := (valid_insert_iff hτ hs hu hv).2 ⟨hne,Or.inr hj⟩
  rw [sideMoment_valid _ h,pairs_insert hτ h hu hv, if_neg (fun w => hi w.1)]
  simp [hi]

private theorem pair_pair (hτ : Function.Involutive τ) (hs : Valid τ S)
    (hu : u ∉ covered S) (hv : v ∉ covered S)
    (hi : part τ S u ∈ pairs τ S) (hj : part τ S v ∈ pairs τ S)
    (hne : part τ S u ≠ part τ S v) :
    sideMoment τ p (insert (u,v) S) =
      mass ((pairs τ S).erase (part τ S u))
        (merge len (part τ S u) (part τ S v)) / coeff p 0 := by
  have h := (valid_insert_iff hτ hs hu hv).2 ⟨hne,Or.inl hi⟩
  rw [sideMoment_valid _ h,pairs_insert hτ h hu hv, if_pos ⟨hi,hj⟩]
  congr 1
  apply mass_merge _ _ hi hj hne
  · intro hk
    have hk' := (mem_filter.mp hk).1
    have hi' := (mem_part_iff_eq hk').mp (mem_union_left _ (self_mem τ S u))
    have hj' := (mem_part_iff_eq hk').mp (mem_union_right _ (self_mem τ S v))
    exact hne (hi'.trans hj'.symm)
  · have h1 := hs.card_eq hτ (part_mem τ S u)
    have h2 := hs.card_eq hτ (part_mem τ S v)
    rw [free_card_two hτ hs hi] at h1
    rw [free_card_two hτ hs hj] at h2
    unfold len
    rw [card_union_of_disjoint (disjoint_of_ne hne)]
    unfold len at h1 h2
    omega

private theorem sum_free (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hs : Valid τ S) (hu : u ∉ covered S)
    (hq : ∑ i ∈ pairs τ S, len i + 1 < (pairs τ S).card) :
    ∑ v ∈ free S univ, sideMoment τ p (insert (u,v) S) = sideMoment τ p S := by
  let s := pairs τ S
  let i := part τ S u
  let g (v : V) := sideMoment τ p (insert (u,v) S)
  let G (B : Finset V) := ∑ v ∈ free S B, g v
  have hD : s ⊆ parts τ S := filter_subset _ _
  have hu' : u ∈ free S univ := mem_sdiff.mpr ⟨mem_univ _,hu⟩
  have hzero (v : V) (hv : v ∉ covered S)
      (hx : i = part τ S v ∨ (i ∉ s ∧ part τ S v ∉ s)) : g v = 0 :=
    entry_zero hτ hs _ _ hu' _ (mem_sdiff.mpr ⟨mem_univ _,hv⟩) hx
  rw [sum_free_parts τ S,← sum_sdiff hD (f := G),sideMoment_valid _ hs]
  by_cases hi : i ∈ s
  · have he : ∑ B ∈ parts τ S \ s, G B = 3 * (mass (s.erase i) len / coeff p 0) := by
      have hG : ∀ B ∈ parts τ S \ s, G B = mass (s.erase i) len / coeff p 0 := by
        intro B hB
        have hm : ∀ v ∈ free S B, g v = mass (s.erase i) len / coeff p 0 := by
          intro v hv
          obtain ⟨hvB,hv'⟩ := mem_sdiff.mp hv
          have hne : part τ S v ∉ s := by
            rw [(mem_part_iff_eq (mem_sdiff.mp hB).1).mp hvB]
            exact (mem_sdiff.mp hB).2
          rw [show g v = sideMoment τ p (insert (v,u) S) from sideMoment_swap _ _ _ _ _]
          exact terminal_pair hτ hs hv' hu hne hi
        unfold G
        rw [sum_congr rfl hm,sum_const,free_card_one hτ hs hB,one_nsmul]
      have hc : (parts τ S \ s).card = 3 := card_parts_sdiff_pairs ht (hs.counts hτ)
      rw [sum_congr rfl hG, sum_const, hc, nsmul_eq_mul, Nat.cast_ofNat]
    have hz : G i = 0 := by
      apply sum_eq_zero
      intro v hv
      apply hzero v (mem_sdiff.mp hv).2
      exact Or.inl ((mem_part_iff_eq (hD hi)).mp (mem_sdiff.mp hv).1).symm
    have hG : ∀ B ∈ s.erase i, G B =
        2 * (mass (s.erase i) (merge len i B) / coeff p 0) := by
      intro B hB
      obtain ⟨hne,hj⟩ := mem_erase.mp hB
      have hm : ∀ v ∈ free S B, g v = mass (s.erase i) (merge len i B) / coeff p 0 := by
        intro v hv
        obtain ⟨hvB,hv'⟩ := mem_sdiff.mp hv
        have heq := (mem_part_iff_eq (hD hj)).mp hvB
        rw [← heq] at hj hne ⊢
        exact pair_pair hτ hs hu hv' hi hj hne.symm
      unfold G
      rw [sum_congr rfl hm,sum_const,free_card_two hτ hs hj,nsmul_eq_mul,Nat.cast_ofNat]
    rw [he,← add_sum_erase _ G hi,hz,zero_add,sum_congr rfl hG,← mul_sum]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← mul_assoc,← mul_assoc,← add_mul,chain_row s len i hi hq]
  · have he : ∑ B ∈ parts τ S \ s, G B = 0 := by
      refine sum_eq_zero fun B hB => sum_eq_zero fun v hv => ?_
      apply hzero v (mem_sdiff.mp hv).2
      right
      rw [(mem_part_iff_eq (mem_sdiff.mp hB).1).mp (mem_sdiff.mp hv).1]
      exact ⟨hi,(mem_sdiff.mp hB).2⟩
    have hG : ∀ B ∈ s, G B = 2 * (mass (s.erase B) len / coeff p 0) := by
      intro B hB
      have hm : ∀ v ∈ free S B, g v = mass (s.erase B) len / coeff p 0 := by
        intro v hv
        obtain ⟨hvB,hv'⟩ := mem_sdiff.mp hv
        have heq := (mem_part_iff_eq (hD hB)).mp hvB
        rw [← heq] at hB ⊢
        exact terminal_pair hτ hs hu hv' hi hB
      unfold G
      rw [sum_congr rfl hm,sum_const,free_card_two hτ hs hB,nsmul_eq_mul,Nat.cast_ofNat]
    rw [he,zero_add,sum_congr rfl hG,← mul_sum]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← mul_assoc,terminal_row s len (by unfold s; omega)]


/-- Conditioning preserves the degree equation for each vertex. -/
theorem sideMoment_degree (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3) (hb : 2*(S.card+1) ≤ p) (u : V) :
    ∑ v, sideMoment τ p (insert (u,v) S) = sideMoment τ p S := by
  by_cases hs : Valid τ S
  · by_cases hu : u ∈ covered S
    · obtain ⟨w,_,hw,_,hunique⟩ := covered_unique_mate hs.1 hu
      rw [sum_eq_single w]
      · rcases matching_insert_old_or_free hw with h | h | h
        · rw [insert_eq_of_mem h]
        · rw [sideMoment_swap,insert_eq_of_mem h]
        · exact (h.1 hu).elim
      · intro v _ hne
        exact sideMoment_invalid _ (fun h => hunique v hne h.1)
      · simp
    have he : free S univ ⊆ (univ : Finset V) := subset_univ _
    rw [← sum_subset he]
    · obtain ⟨h₁,h₂⟩ := hs.budget hτ ht hV
      exact sum_free hτ ht hs hu (by omega)
    · intro v hv hn
      have hc : v ∈ covered S := by
        by_contra h
        exact hn (mem_sdiff.mpr ⟨hv,h⟩)
      exact sideMoment_invalid _ (fun h => not_isMatching_insert_free_covered hu hc h.1)
  rw [sideMoment_invalid _ hs]
  exact sum_eq_zero fun v _ => sideMoment_invalid _ fun h => hs (h.mono (subset_insert (u,v) S))

#print axioms sideMoment_degree

end TerminalChains
