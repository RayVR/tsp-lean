import LinkPairs.Lift

/-!
# Prices on the ends of links

A part that gets no edge of the row must collect the full price
from its own ends of unprotected edges. Each end has one budget
across all rows. The largest part of each row needs no payment.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {X : Finset E} {w : V → E → ℕ} {B : ℕ}

/-- One row must pay for each small shore that the row misses. -/
def CoversCuts (g : E → V × V) (X Z : Finset E) (w : V → E → ℕ) (B : ℕ) : Prop :=
  ∀ A : Finset V, A.Nonempty → A.card ≤ Aᶜ.card → Disjoint X (border g A) →
    B ≤ ∑ e ∈ border g A \ Z, w (pin g A e) e

private theorem end_share {Y : Type} [DecidableEq Y] (f : V → Y) (C : Finset Y)
    (e : E) (m : V → ℕ) :
    (∑ c ∈ C, if e ∈ border g (block f c) then m (pin g (block f c) e) else 0) ≤
      m (g e).1 + m (g e).2 := by
  refine le_trans (b := ∑ c ∈ C, ((if f (g e).1 = c then m (g e).1 else 0) +
    (if f (g e).2 = c then m (g e).2 else 0))) (sum_le_sum fun c _ => ?_) ?_
  · by_cases h : f (g e).1 = c <;> by_cases u : f (g e).2 = c <;>
      simp [mem_border,h,u,pin]
  rw [sum_add_distrib]
  simp only [sum_ite_eq]
  split_ifs <;> omega

theorem CoversCuts.rank [Nonempty V] (h : CoversCuts g X Z w B) (hg : Connected g univ)
    (P : Finset E) :
    B * repairRank g X P ≤ ∑ e ∈ P \ Z, if e ∈ X then 0 else
      w (g e).1 e + w (g e).2 e := by
  obtain ⟨f,hf,hd⟩ := repair_rank_labels hg X P
  let L := univ.image f
  obtain ⟨r,hr,hm⟩ := exists_max_image L (fun c => (block f c).card)
    (univ_nonempty.image f)
  let C := L.erase r
  have hu (c) (hc : c ∈ C) : B ≤
      ∑ e ∈ P \ Z, if e ∈ border g (block f c) then w (pin g (block f c) e) e else 0 := by
    obtain ⟨hn,hh⟩ := mem_erase.mp hc
    have he (e) (he : e ∈ border g (block f c)) : e ∉ X ∧ e ∈ P := by
      have hn : ¬(e ∈ X ∨ e ∉ P) := fun h => mem_border.mp he (by
        simp only [mem_block,hf e h])
      tauto
    obtain ⟨v,_,hv⟩ := mem_image.mp hh
    have hs : block f r ⊆ (block f c)ᶜ := fun u hu => mem_compl.mpr fun hh =>
      hn ((mem_block.mp hh).symm.trans (mem_block.mp hu))
    have hb := h (block f c) ⟨v,mem_block.mpr hv⟩ ((hm c hh).trans (card_le_card hs))
      (disjoint_left.mpr (fun e h h' => (he e h').1 h))
    rw [← sum_filter]
    rw [show (P \ Z).filter (fun e => e ∈ border g (block f c)) =
        border g (block f c) \ Z by
      ext e
      simp only [mem_filter,mem_sdiff]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(he e h.1).2,h.2⟩,h.1⟩⟩]
    exact hb
  have hsum := sum_le_sum hu
  rw [sum_const,smul_eq_mul,show C.card = repairRank g X P by
    rw [← hd]; exact card_erase_of_mem hr,mul_comm,sum_comm] at hsum
  refine hsum.trans (sum_le_sum fun e _ => ?_)
  by_cases he : e ∈ X
  · simp [he,mem_border,hf e (.inl he)]
  rw [if_neg he]
  exact end_share f C e (fun v => w v e)

omit [DecidableEq I] in
/-- Each edge can pay at most half the cost of one connector.
Two copies of every row can then use disjoint connectors. -/
theorem cut_shares [Nonempty V] (hg : Connected g univ)
    {s : I → Finset E} {m : I → V → E → ℕ} (hb : 0 < B)
    (hc : ∀ i, CoversCuts g (s i) Z (m i) (2 * B))
    (he : ∀ e ∉ Z, (∑ i, if e ∈ s i then 0 else
      m i (g e).1 e + m i (g e).2 e) ≤ B) (P : Finset E) :
    2 * (∑ i, repairRank g (s i) P) ≤ (P \ Z).card := by
  have h := sum_le_sum (s := univ) fun i _ => (hc i).rank hg P
  rw [← mul_sum,sum_comm] at h
  have hu := h.trans (sum_le_sum fun e h => he e (mem_sdiff.mp h).2)
  rw [sum_const,smul_eq_mul,mul_comm 2 B,mul_assoc,mul_comm _ B] at hu
  exact Nat.le_of_mul_le_mul_left hu hb

#print axioms cut_shares

end
end RailBridge.SixBlock
