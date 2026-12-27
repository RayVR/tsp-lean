import LinkPaths.Extension

/-!
# A budget for repeated prescriptions

Keep one representative of each prescribed color.
Charge one unit at each end of every other prescribed edge.
This pays for all repetitions on all cuts at once.
-/

namespace RailBridge.Precolor
open Finset Uniform
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : E → V × V} {M : Finset E} {c : E → I}

omit [Fintype V] [Fintype E] [Fintype I] [DecidableEq E] in
theorem representatives (M : Finset E) (c : E → I) :
    ∃ N ⊆ M, Set.InjOn c N ∧ N.card = (M.image c).card := by
  obtain ⟨N,hN,hn⟩ := Set.exists_subset_bijOn (M : Set E) c
  let N' := (M.finite_toSet.subset hN).toFinset
  have hh : (N' : Set E) = N := Set.Finite.coe_toFinset _
  have hi : Set.InjOn c N' := hh.symm ▸ hn.injOn
  have hm : N'.image c = M.image c := by
    apply coe_injective
    rw [coe_image,coe_image,hh,hn.image_eq]
  exact ⟨N',fun _ he => hN (hh ▸ (show _ ∈ (N' : Set E) from he)),hi,
    (card_image_of_injOn hi).symm.trans (congrArg card hm)⟩

def ends (g : E → V × V) (R : Finset E) (v : V) : ℕ :=
  ∑ e ∈ R, ((if (g e).1 = v then 1 else 0) + if (g e).2 = v then 1 else 0)

omit [Fintype E] [DecidableEq E] in
theorem ends_sum (g : E → V × V) (R : Finset E) :
    ∑ v, ends g R v = 2 * R.card := by
  rw [show (∑ v, ends g R v) = _ from sum_comm (s := univ) (t := R)
    (f := fun v e => (if (g e).1 = v then 1 else 0) + if (g e).2 = v then 1 else 0)]
  simp [sum_add_distrib,Nat.mul_comm]

omit [Fintype V] in
theorem pays (g : E → V × V) (R : Finset E) (S : Finset V) :
    (R ∩ border g S).card ≤ ∑ v ∈ S, ends g R v := by
  rw [← filter_mem_eq_inter,card_filter]
  unfold ends
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro e _
  rw [sum_add_distrib]
  by_cases hx : (g e).1 ∈ S <;> by_cases hy : (g e).2 ∈ S <;> simp [hx,hy]

#print axioms representatives
#print axioms ends_sum
#print axioms pays

omit [Fintype V] [Fintype I] in
theorem loss (g : E → V × V) (S : Finset V) {N : Finset E}
    (hi : Set.InjOn c N) :
    (border g S).card ≤ width g M c S + ∑ v ∈ S, ends g (M \ N) v := by
  let X := border g S ∩ M
  have hs : (X ∩ N).card ≤ (seen g M c S).card := by
    have hh : Set.InjOn c (X ∩ N : Finset E) :=
      hi.mono fun _ he => (mem_inter.mp he).2
    rw [← card_image_of_injOn hh]
    exact card_le_card (image_mono c inter_subset_left)
  have hn : (X \ N).card ≤ ∑ v ∈ S, ends g (M \ N) v := by
    refine le_trans (card_le_card ?_) (pays g (M \ N) S)
    intro e he
    simp only [X,mem_inter,mem_sdiff] at he ⊢
    tauto
  rw [width,add_assoc,← card_sdiff_add_card_inter (border g S) M]
  exact Nat.add_le_add_left
    ((card_sdiff_add_card_inter X N).symm.le.trans (by omega)) _

/-- For k colors and minimum cut 2k, any k repetitions are possible
in addition to the first prescribed edge of each color. -/
theorem repeats [Nonempty I] (M : Finset E) (c : E → I)
    (hk : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      2 * Fintype.card I ≤ (border g S).card)
    (hm : M.card ≤ (M.image c).card + Fintype.card I) :
    ∃ p : E → I, (∀ e ∈ M, p e = c e) ∧
      ∀ i, Connected g (univ.filter fun e => p e = i) := by
  obtain ⟨N,hn,hi,hh⟩ := representatives M c
  refine extend (ends g (M \ N)) ?_ fun S hs ht => (hk _ hs ht).trans (loss g S hi)
  rw [ends_sum]
  have := card_sdiff_add_card_eq_card hn
  omega

#print axioms loss
#print axioms repeats

/-- Two prescriptions per color suffice without a separate cut test
on the unmarked graph. -/
theorem twice [Nonempty I] (M : Finset E) (c : E → I)
    (hk : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      2 * Fintype.card I ≤ (border g S).card)
    (hm : ∀ i, (M.filter fun e => c e = i).card ≤ 2) :
    ∃ p : E → I, (∀ e ∈ M, p e = c e) ∧
      ∀ i, Connected g (univ.filter fun e => p e = i) := by
  apply repeats M c hk
  calc
    M.card = ∑ i ∈ M.image c, (M.filter fun e => c e = i).card :=
      card_eq_sum_card_fiberwise fun _ => mem_image_of_mem _
    _ ≤ ∑ _ ∈ M.image c, 2 := sum_le_sum fun i _ => hm i
    _ ≤ _ := by
      have := card_le_univ (M.image c)
      rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      omega

#print axioms twice

end
end RailBridge.Precolor
