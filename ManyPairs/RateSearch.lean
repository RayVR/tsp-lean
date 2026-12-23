import ManyPairs.RateCuts
import ManyPairs.RatePrice
import Prescribed.PaidWalks

/-!
# A price bound from reduced frequencies on a quartic graph

Choose rates for the omitted edges from the cut and vertex conditions.
The other edges retain their original rates.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- Except at the root, omitted edges can have frequency two ninths.
One sixth suffices if the search set has minimum degree two. -/
theorem atom_search_cost [Nontrivial V]
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (A : Finset E) (ha : Connected g A)
    (r : V) (H : Finset E) (hh : H ⊆ Aᶜ)
    (hr : 2 ≤ (star g r ∩ A).card → star g r \ A ⊆ H)
    (a u : ℕ) (ha0 : 0 < a) (hu : u ≤ a) (hu2 : a ≤ 2*u)
    (hstrict : u < a → SixCuts g ∧ 4 ≤ Fintype.card V)
    (hdeg : 2*a ≤ 3*u ∨ ∀ v, 2 ≤ (star g v ∩ A).card)
    (w z : E → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hi : ∀ e ∈ A, 0 ≤ z e ∧ (2*w e ≤ 2*b + z e ∨
      ∃ d ∈ A, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)))
    (hm : ∀ v, ((star g v ∩ A).filter fun e => w e < b).card ≤ 1)
    (ho : ∀ e ∉ A, 2*(a : ℝ)*b ≤
      (2*(a : ℝ) - (if e ∈ H then (a : ℝ) else (u : ℝ))) * w e + (a : ℝ)*z e) :
    PaidWalks g w (2*b - ∑ e, z e) := by
  intro s hs
  obtain ⟨L,h,hall,hpri⟩ := spanning_search g hl A ha r (fun e => -w e)
  obtain ⟨D,hout,hd⟩ := h.low_outside hall
  let p (e : E) := if e ∈ Aᶜ ∧ e ∉ H then u else if e ∈ D then a else 2*a
  have hp (e) (he : e ∉ D) : p e = 2*a := by
    simp [p,he,show e ∈ A by simpa using (mt (fun hm => hout hm) he : e ∉ Aᶜ)]
  have hcap (e) : p e ≤ 2*a := by unfold p; split_ifs <;> omega
  have hlower (e) : u ≤ p e := by unfold p; split_ifs <;> omega
  have hmid (e) (he : e ∈ A) : a ≤ p e := by
    simp only [p,mem_compl,he,not_true_eq_false,false_and,ite_false]
    split <;> omega
  have hroot (hsize : 2 ≤ (star g r ∩ A).card) (e) (he : e ∈ star g r) : a ≤ p e := by
    by_cases heA : e ∈ A
    · exact hmid e heA
    have heH := hr hsize (mem_sdiff.mpr ⟨he,heA⟩)
    simp [p,heH,hout (hh heH)]
  have horig := h.rate_boundary hg (fun h => (hstrict h).1) hd p hlower hu2 hp hmid hdeg
  have hpair := h.rate_pair hg hstrict hd hall p hlower hu2 hp hmid hroot
  have htype (e) : p e ≤ a ∨ p e = 2*a := by unfold p; split_ifs <;> omega
  have hex (x) : ∃ e ∈ star g x, p e = 2*a := by
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨c,hc,he⟩ := h.link_crosses (fun u => decide (u = x)) ⟨y,x,by simp [hy]⟩
    exact ⟨c.link,mem_filter.mpr ⟨mem_univ _,he⟩,hp _ (hd c hc).1⟩
  obtain ⟨q,hq,X,he,ht,hf,hport⟩ :=
    h.many_rates hd p a hl ha0 hcap horig hg hp htype hex (fun M v hm hs _ => hpair M v hm hs)
  have hcount := h.reserve hl (fun v => by rw [hg.degree]; decide) hall hout hd
  simp only [hg.degree,Nat.sub_self,sum_const_zero,add_zero] at hcount
  have hdis := high_single hd
  obtain ⟨i,hcost⟩ := rate_price_row ha0 hdis hout hh hcount hq hf hb w z
    (fun e hn => (hi e (by simpa using hn)).1)
    (by
      intro e he
      have hA : e ∈ A := by
        by_contra hne
        exact disjoint_left.mp hdis he (hout (mem_compl.mpr hne))
      apply (hi e hA).2.resolve_right
      rw [← hall]
      exact h.single_no_parallel he)
    (by
      intro e he
      split
      · next hh' => exact ho e (mem_compl.mp hh')
      next hn =>
        have hiA : e ∈ A := by simpa using hn
        have hm' : ∀ v, ((star g v ∩ A).filter fun e => -b < -w e).card ≤ 1 :=
          fun v => by simpa only [neg_lt_neg_iff] using hm v
        have hh := h.discount hall hd _ hpri hm' e he hiA
        exact le_add_of_le_of_nonneg (by simpa using hh) (hi e hiA).1)
    hport s hs
  exact ⟨_,_,fun e _ => hl e,he i,ht i,by linarith only [hcost]⟩

#print axioms atom_search_cost

end
end RailBridge.Paired
