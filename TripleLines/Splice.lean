import TripleLines.Shared

/-!
# The four-edge saving survives substitution

Pay the crossing edges on just one side. Free crossings
there can become paid after contraction. The common labels
of the two sides cover this increase exactly where needed.
-/

namespace RailBridge.PairRank
open Finset Module
noncomputable section

open Paired Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : E → Fin 4} {P : Finset E} {S : Finset V}
variable {Y : Type} [DecidableEq Y] {f : Fin 3 × Bool → V → Y}

def shoreSum (S : Finset V) (f : Fin 3 × Bool → V → Y) :=
  ∑ i, ((S.image (f i)).card - 1)

def sharedSum (S : Finset V) (f : Fin 3 × Bool → V → Y) :=
  ∑ i, ((shared S (f i)).card - 1)

private theorem side_reserve (r : S) (hg : Quartic (sideGraph g S)) (hp : Proper (sideGraph g S) k)
    (ht : Reserve (sideGraph g S) k)
    (hf : ∀ i e, e ∈ color (cut k i.1) i.2 ∨ e ∉ P → f i (g e).1 = f i (g e).2) :
    (∀ i, (shared S (f i)).Nonempty) ∧
    2 * shoreSum S f ≤ (P ∩ inside g S).card ∧
    (shoreSum S f = 0 ∨ 2 * shoreSum S f + 4 ≤
      (P \ inside g Sᶜ).card + 2 * sharedSum S f) := by
  let X (i : Fin 3 × Bool) := color (cut k i.1) i.2
  have h₂ (i : Fin 3 × Bool) : (X i ∩ border g S).card = 2 := by
    rw [← side_cut]
    exact two_at_star hp none i.1 i.2
  have h₄ : (border g S).card = 4 := by rw [← side_cut,hg.degree]
  choose a hx ha hv hs using fun i : Fin 3 × Bool =>
    side_label (X := X i) (f := f i) r (even_color (hp.parity i.1) hg i.2)
      (two_at_star hp none i.1 i.2) (fun e he => hf i e (.inl he))
  let W i := extra g (X i) S (f i)
  have cost (Q : Finset E)
      (hQ : ∀ i e, e ∉ Q → a i (sideGraph g S e).1 = a i (sideGraph g S e).2) :
      shoreSum S f = 0 ∨ 2 * shoreSum S f + 4 ≤ Q.card := by
    have hr := ht Q a (by
      intro i e he
      rcases he with he|he
      · exact hx i e he
      exact hQ i e he)
    simpa only [deficit,ha,shoreSum] using hr
  refine ⟨fun i => ⟨_,hs i⟩,?_,?_⟩
  · have h := cost ((P ∩ inside g S) ∪ border g S) (by
      intro i e he
      obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_union.mpr he)
      refine side_flat (hx i) (hv i) (hs i) (hf i) e ?_ ?_
      · intro hh
        obtain ⟨he',hh⟩ := mem_sdiff.mp hh
        have : (g e).1 ∈ S ↔ (g e).2 ∈ S := not_not.mp (mt mem_border.mpr h₂)
        simp only [mem_inside,mem_compl] at hh
        exact h₁ (mem_inter.mpr ⟨he',mem_inside.mpr (by tauto)⟩)
      unfold extra
      split
      · exact fun h => h₂ (mem_sdiff.mp h).1
      simp)
    have := card_union_le (P ∩ inside g S) (border g S)
    omega
  have h := cost ((P \ inside g Sᶜ) ∪ univ.biUnion W) (by
    intro i e he
    obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_union.mpr he)
    exact side_flat (hx i) (hv i) (hs i) (hf i) e h₁
      (fun h => h₂ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)))
  have ht' : (univ.biUnion W).card ≤ 2 * sharedSum S f := by
    unfold sharedSum
    rw [mul_sum]
    exact card_biUnion_le.trans (sum_le_sum fun i _ => extra_bound h₄ (h₂ i) _)
  have := card_union_le (P \ inside g Sᶜ) (univ.biUnion W)
  omega

theorem Reserve.splice (r : S) (s : ↥(Sᶜ))
    (hg : Quartic (sideGraph g S)) (hg' : Quartic (sideGraph g Sᶜ))
    (hp : Proper (sideGraph g S) k) (hp' : Proper (sideGraph g Sᶜ) k)
    (ht : Reserve (sideGraph g S) k) (ht' : Reserve (sideGraph g Sᶜ) k) :
    Reserve g k := by
  intro Y _ P f hf
  obtain ⟨hs,h₁,h₂⟩ := side_reserve r hg hp ht hf
  obtain ⟨_,h₃,h₄⟩ := side_reserve s hg' hp' ht' hf
  have h : (∑ i, deficit (f i)) + sharedSum S f = shoreSum S f + shoreSum Sᶜ f := by
    unfold sharedSum shoreSum
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => share_deficit (hs i)
  have he : sharedSum Sᶜ f = sharedSum S f := by
    simp only [sharedSum,shared,compl_compl,inter_comm]
  rw [compl_compl,he] at h₄
  have := card_sdiff_add_card_inter P (inside g S)
  have := card_sdiff_add_card_inter P (inside g Sᶜ)
  omega

#print axioms Reserve.splice

end
end RailBridge.PairRank
