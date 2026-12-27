import LinkPairs.Colors

/-!
# Orient half of each star outwards

Ignore loops. Hall's theorem assigns the edges to the tail slots.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {M : Finset E} {z : V → Bool} {T : I → Finset E}

theorem half_stars (hm : ∀ e, e ∈ M ↔ (g e).1 ≠ (g e).2)
    (he : ∀ v, Even (star g v).card) :
    ∃ t : E → V, (∀ e ∈ M, e ∈ star g (t e)) ∧
      ∀ v, 2 * (M.filter fun e => t e = v).card = (star g v).card := by
  choose d hd using he
  have hs (U : Finset V) : 2 * (∑ v ∈ U, d v) + (border g U).card =
      2 * (M ∩ contacts g U).card := by
    have h := sum_congr (s₁ := univ) rfl fun e _ => contact_ends g U e
    rw [sum_add_distrib,← mul_sum,sum_comm] at h
    simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at h
    have hsub : contacts g U ⊆ M := fun e h => (hm e).mpr (mem_contacts.mp h).1
    rw [inter_eq_right.mpr hsub]
    simpa only [hd,sum_add_distrib,← two_mul,mul_sum] using h
  have hu : M ∩ contacts g univ = M := by ext; simp [mem_contacts,hm]
  have hz : border g univ = ∅ := by ext; simp [mem_border]
  have hb := hs univ
  rw [hu,hz,card_empty] at hb
  obtain ⟨t,ht,hc⟩ := tails (S := univ) g M d (by omega) (fun U _ => by
    have := hs U
    omega)
  exact ⟨t,fun e h => (ht e h).2,fun v => by rw [hc v (mem_univ v),hd,two_mul]⟩

/-- At a block, place the specified ends at a separate vertex. -/
def splitEnds (l : V → I) (T : I → Finset E) (g : E → V × V) (e : E) :
    (I × Bool) × (I × Bool) :=
  Prod.map (fun v => (l v, decide (e ∈ T (l v)))) (fun v => (l v, decide (e ∈ T (l v)))) (g e)

omit [Fintype V] [Fintype I] [DecidableEq V] in
theorem splitEnds_nonloop (l : V → I) (T : I → Finset E) (g : E → V × V) (e : E) :
    e ∈ changes g l ↔ (splitEnds l T g e).1 ≠ (splitEnds l T g e).2 := by
  simp only [changes,mem_filter,mem_univ,true_and,splitEnds,Prod.map,ne_eq,Prod.mk.injEq]
  by_cases h : l (g e).1 = l (g e).2 <;> simp [h]

omit [Fintype V] [Fintype I] [DecidableEq V] in
theorem split_star (l : V → I) (T : I → Finset E) (g : E → V × V) (i : I) (b : Bool) :
    star (splitEnds l T g) (i,b) =
      (star (Prod.map l l ∘ g) i).filter fun e => decide (e ∈ T i) = b := by
  ext e
  simp only [star_ends,mem_filter]
  rw [← splitEnds_nonloop]
  simp only [changes,mem_filter,mem_univ,true_and,splitEnds,Function.comp_apply,Prod.map,Prod.mk.injEq]
  by_cases h : l (g e).1 = i <;> by_cases j : l (g e).2 = i <;> simp [h,j]

#print axioms half_stars

end
end RailBridge.SixBlock
