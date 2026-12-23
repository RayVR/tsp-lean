import ManyPairs.RateCuts
import Prescribed.Rates

/-!
# Marked pairs and the vertex allowance

First apply the pair law. Connectivity then forces a high frequency at each vertex.
This permits the extra vertex constraints in the second application.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V}

theorem tier_rows [Nontrivial V]
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (A R : Finset E) (hr : R ⊆ A)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2 ∧ M j ⊆ A)
    (hv : Function.Injective v)
    (hc : ∀ X : Finset E, EvenState g X →
      (∀ j, (X ∩ M j).Nonempty) → Connected g (X ∪ R)) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ i, Connected g (X i ∪ R)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) =
        q * (if e ∈ A then 2 else 1)) ∧
      ∀ x, (∑ i, portCharge (X i ∩ star g x).card) ≤ 3*q := by
  let p (e : E) : ℕ := if e ∈ A then 2 else 1
  have hp (e : E) : 1 ≤ p e := by simp [p]; split <;> omega
  have hcap (e : E) : p e ≤ 2 * 1 := by simp [p]; split <;> omega
  have htype (e : E) : p e ≤ 1 ∨ p e = 2 * 1 := by
    by_cases he : e ∈ A
    · exact .inr (by simp [p,he])
    · exact .inl (by simp [p,he])
  have horig (f : V → Bool) (hn : PathSubtour.Nonconstant f) :
      4 * 1 ≤ ∑ e, p e * jump (f (g e).1) (f (g e).2) := by
    calc
      4 * 1 ≤ boundary g f := hg.cuts f hn
      _ ≤ ∑ e, p e * jump (f (g e).1) (f (g e).2) := by
        apply sum_le_sum
        intro e _
        by_cases he : f (g e).1 = f (g e).2 <;> simp [jump,he,hp e]
  have hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j) := by
    intro i j hij hvij
    exact (hij (hv hvij)).elim
  have hm' (j : J) : M j ⊆ star g (v j) ∧ (M j).card = 2 :=
    ⟨(hm j).1,(hm j).2.1⟩
  have hh (j : J) (e : E) (he : e ∈ M j) : p e = 2 * 1 := by
    simp [p,(hm j).2.2 he]
  have outside_two (B : Finset E) (hB : B.card = 2)
      (f : V → Bool) (hcross : ∀ e ∈ B, f (g e).1 ≠ f (g e).2) :
      2 ≤ ∑ e ∈ univ \ B, p e * jump (f (g e).1) (f (g e).2) := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < B.card by rw [hB]; decide)
    have hn : PathSubtour.Nonconstant f := ⟨(g e).1,(g e).2,hcross e he⟩
    have hcut := hg.cuts f hn
    rw [sum_cut_rates]
    let C := univ.filter fun e => f (g e).1 ≠ f (g e).2
    have hC : 4 ≤ C.card := by
      simpa only [C,card_filter,ne_eq,ite_not,boundary,jump] using hcut
    have hs : B ⊆ C := fun e he => mem_filter.mpr ⟨mem_univ _,hcross e he⟩
    calc
      2 ≤ (C \ B).card := by rw [card_sdiff hs]; omega
      _ = ∑ _e ∈ C \ B, 1 := by simp
      _ ≤ ∑ e ∈ C \ B, p e := sum_le_sum fun e _ => hp e
  have hc' (j : J) (f : V → Bool)
      (hcross : ∀ e ∈ M j, f (g e).1 ≠ f (g e).2) :
      2 * 1 ≤ ∑ e ∈ univ \ M j, p e * jump (f (g e).1) (f (g e).2) := by
    exact outside_two (M j) (hm j).2.1 f hcross
  have hb (e : E) : p e = 1 ∨ p e = 2 := by
    by_cases he : e ∈ A
    · exact .inr (by simp [p,he])
    · exact .inl (by simp [p,he])
  obtain ⟨q₀,hq₀,Y,hY,hfreqY,hoddY⟩ :=
    many_pairs hl hg.cuts v M hm' hd p hb
  have hhitY (j : J) (i : Fin (3 * q₀)) : (Y i ∩ M j).Nonempty := by
    apply pair_hit (hm j).2.1
    · intro e he
      rw [hfreqY e,hh j e he]
    · exact hoddY j
  have hconnY (i : Fin (3 * q₀)) : Connected g (Y i ∪ R) :=
    hc (Y i) (hY i) fun j => hhitY j i
  have hex (x : V) : ∃ e ∈ star g x, p e = 2 * 1 := by
    by_contra hn
    have hnotA (e : E) (he : e ∈ star g x) : e ∉ A := by
      intro heA
      exact hn ⟨e,he,by simp [p,heA]⟩
    have hRdis : Disjoint R (star g x) := disjoint_left.mpr fun e heR heS =>
      hnotA e heS (hr heR)
    have hdegree (i : Fin (3 * q₀)) : 2 ≤ (Y i ∩ star g x).card := by
      obtain ⟨y,hy⟩ := exists_ne x
      have hproper : ({x} : Finset V) ≠ univ := fun heq =>
        hy (mem_singleton.mp (heq.symm ▸ mem_univ y))
      have hpos := connected_border_pos (hconnY i) {x} (singleton_nonempty x) hproper
      have hstar : star g x = border g {x} := by
        ext e
        simp [Paired.star]
      rw [← hstar] at hpos
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hRdis,union_empty] at hpos
      obtain ⟨k,hk⟩ := CycleMidpoint.degree_even (hY i) x
      omega
    have hlower : 2 * (3 * q₀) ≤ ∑ i, (Y i ∩ star g x).card := by
      calc
        2 * (3 * q₀) = ∑ _i : Fin (3 * q₀), 2 := by simp; ring
        _ ≤ _ := sum_le_sum fun i _ => hdegree i
    have htotal : (∑ i, (Y i ∩ star g x).card) = 4 * q₀ := by
      calc
        _ = ∑ e ∈ star g x, ∑ i, if e ∈ Y i then 1 else 0 :=
          sum_inter_counts (X := Y) (star g x)
        _ = ∑ _e ∈ star g x, q₀ := by
          apply sum_congr rfl
          intro e he
          rw [hfreqY e]
          simp [p,hnotA e he]
        _ = 4 * q₀ := by rw [sum_const,hg.degree]; simp [nsmul_eq_mul]
    omega
  have hthird : ∀ (B : Finset E) (x : V), B ⊆ star g x → B.card = 2 →
      (∀ e ∈ B, p e = 2 * 1) →
      (∃ e ∈ star g x \ B, p e = 2 * 1) →
      ∀ f : V → Bool, (∀ e ∈ B, f (g e).1 ≠ f (g e).2) →
        2 * 1 ≤ ∑ e ∈ univ \ B, p e * jump (f (g e).1) (f (g e).2) := by
    intro B _ _ hB _ _ f hcross
    exact outside_two B hB f hcross
  obtain ⟨q,hq,X,hX,hfreq,hhit,hport⟩ :=
    port_pair_rates hg hl p 1 (by decide) hcap horig v M hm' hd hh hc'
      htype hex hthird
  refine ⟨1 * q,by omega,X,hX,?_,?_,hport⟩
  · intro i
    exact hc (X i) (hX i) fun j => hhit j i
  · intro e
    simpa [p] using hfreq e

#print axioms tier_rows

end
end RailBridge.Paired
