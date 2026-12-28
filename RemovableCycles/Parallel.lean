import RemovableCycles.Basic
import ForkGraph

/-!
# The four parallel edges

Each pair of edges is a removable cycle. Give the six pairs equal weight.
-/

namespace RailBridge.RemovableCycles
open Finset Uniform Paired CycleMidpoint
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {v : V} {m : Finset E → ℝ} {A : Finset E} {e f : E}

private def bigons (A : Finset E) : ℝ := if A.card = 2 then 1/3 else 0

omit [DecidableEq V] in
private theorem bigon_pair (hne : e ≠ f) : joint bigons e f = 1/3 := by
  unfold joint
  rw [sum_eq_single_of_mem {e,f} (mem_univ _)]
  · simp [bigons,card_pair hne]
  intro A _ ha
  by_cases hs : e ∈ A ∧ f ∈ A
  · have hc : A.card ≠ 2 := by
      intro h
      exact ha (eq_of_subset_of_card_le (show ({e,f} : Finset E) ⊆ A by
        simp [insert_subset_iff,hs]) (by rw [card_pair hne,h])).symm
    simp [bigons,hc]
  simp [hs]

omit [DecidableEq V] in
private theorem bigon_unit (hn : Fintype.card E = 4) (e : E) : joint bigons e e = 1 := by
  have h : ∑ f, joint bigons e f = 2 * joint bigons e e := by
    rw [joint_sum,joint,mul_sum]
    refine sum_congr rfl fun A _ => ?_
    by_cases ha : A.card = 2 <;> by_cases he : e ∈ A <;> simp [bigons,ha,he]
  have hh : ∑ f ∈ univ.erase e, joint bigons e f = 1 := by
    rw [sum_congr rfl (g := fun _ => (1/3 : ℝ))
      (fun f hf => bigon_pair (mem_erase.mp hf).1.symm),sum_const,nsmul_eq_mul,
      card_erase_of_mem (mem_univ _),card_univ,hn]
    norm_num
  rw [← sum_erase_add _ _ (mem_univ e),hh] at h
  linarith

theorem parallel (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V)
    [Subsingleton (Rest v)] : ∃ m, Cover g m := by
  have hs : star g v = univ := by
    apply eq_univ_of_forall
    intro e
    rw [star_iff hl]
    by_contra! hn
    exact hl e (congrArg Subtype.val (Subsingleton.elim (⟨(g e).1,hn.1⟩ : Rest v)
      ⟨(g e).2,hn.2⟩))
  have hn : Fintype.card E = 4 := by rw [← card_univ,← hs,hg.degree]
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (star g v).card by rw [hg.degree]; decide)
  obtain ⟨u,_⟩ := other_end_of_star he
  have ends (d) : g d = (v,u.val) ∨ g d = (u.val,v) := by
    obtain ⟨w,hw⟩ := other_end_of_star (g := g) (v := v) (d := d) (hs ▸ mem_univ d)
    rwa [Subsingleton.elim u w]
  refine ⟨bigons,⟨⟨fun A => by unfold bigons; split_ifs <;> norm_num,?_,bigon_unit hn⟩,
    fun _ _ h => (bigon_pair h).le⟩⟩
  intro A ha
  have hA : A.card = 2 := by
    by_contra h
    simp [bigons,h] at ha
  refine ⟨⟨card_pos.mp (by omega),?_,?_⟩,?_⟩
  · intro F
    have hh (d) : F (g d).1 + F (g d).2 = F v + F u.val := by
      rcases ends d with he|he <;> simp [he,add_comm]
    simp only [hh,sum_const,hA,two_smul,CharTwo.add_self_eq_zero]
  · intro B hb hne he
    have ht := Nat.even_iff.mp (degree_even he v)
    rw [hs,inter_univ] at ht
    have := card_pos.mpr hne
    exact eq_of_subset_of_card_le hb (by omega)
  intro F hF
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < Aᶜ.card by rw [card_compl,hA,hn]; decide)
  have h : F v = F u.val := by
    rcases ends d with he|he <;> simpa [he,eq_comm] using hF d hd
  have hall (x : V) : F v = F x := by
    by_cases hx : x = v
    · rw [hx]
    exact h.trans (congrArg (fun t : Rest v => F t.val) (Subsingleton.elim u ⟨x,hx⟩))
  exact fun x y => (hall x).symm.trans (hall y)

end
end RailBridge.RemovableCycles
