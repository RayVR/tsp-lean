import FreeCorrection
import RepairLaw
import PartitionCharge

/-!
# Two even sets with specified bits

Contract the free edges. Use a total vertex charge of four to cover small cuts.
Two disjoint sets can each connect the graph with the free edges.
Use each set to correct the parity of specified bits on the other edges.
-/

namespace RailBridge

open Finset Uniform

variable {V E : Type} [Fintype V] [Nonempty V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset E}

/-- Each required edge has its specified bit in one or two sets.
The two sets can have different specifications. -/
theorem two_even_choices
    (w : V → ℕ) (htot : ∑ v, w v ≤ 4)
    (hw : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      (∀ e ∈ S, z (g e).1 = z (g e).2) →
      4 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card +
        ∑ v ∈ univ.filter (fun v => z v = true), w v)
    (d : Bool → E → Bool) :
    ∃ X : Bool → Finset E, (∀ i, EvenState g (X i)) ∧
      ∀ e ∉ S, ∃ i, decide (e ∈ X i) = d i e := by
  have hall : Connected g univ := by
    intro z hz u v
    by_contra h
    have ht := hw z ⟨u,v,h⟩ (fun e _ => hz e (mem_univ e))
    have hn := hw (fun t => !z t) ⟨u,v,by simpa using h⟩
      (fun e _ => by dsimp; rw [hz e (mem_univ e)])
    have he := sum_filter_add_sum_filter_not univ (fun v => z v = true) w
    have hne : (univ.filter fun v => (!z v) = true) =
        univ.filter fun v => ¬ z v = true := by ext; simp
    rw [hne] at hn
    have hz' : ∀ e, z (g e).1 = z (g e).2 := fun e => hz e (mem_univ _)
    simp only [hz',ne_eq,not_true_eq_false,filter_False,card_empty,zero_add] at ht hn
    omega
  have hb (P : Finset E) (f : V → V)
      (hf : ∀ e, e ∈ S ∨ e ∉ P → f (g e).1 = f (g e).2) :
      2 * ((univ.image f).card - 1) ≤ P.card := by
    by_cases ht : 1 < (univ.image f).card
    · have h := partition_edges g f 4 w (fun j hj ht' => by
        obtain ⟨v,_,hv⟩ := mem_image.mp hj
        obtain ⟨u,hu⟩ := ht'
        have h := hw (fun i => decide (f i = j)) ⟨u,v,by simp [hu,hv]⟩
          (fun e he => by dsimp; rw [hf e (.inl he)])
        simpa only [decide_eq_true_eq] using h) ht
      have hle : (univ.filter fun e => f (g e).1 ≠ f (g e).2).card ≤ P.card :=
        card_le_card fun e he => by_contra fun hP => (mem_filter.mp he).2 (hf e (.inr hP))
      omega
    omega
  obtain ⟨F,hf,hc⟩ := (repair_counts_iff (g := fun _ : Bool => g)
    (S := fun _ => S) (b := fun _ => 1) (fun _ => hall)).mp (by
      intro P f h
      rw [Fintype.sum_bool,sum_const,smul_eq_mul,mul_one]
      have h₀ := hb P (f false) (h false)
      have h₁ := hb P (f true) (h true)
      omega)
  have hx (i) : ∃ X, EvenState g X ∧
      ∀ e ∉ S ∪ F i, decide (e ∈ X) = d i e := by
    let R := (S ∪ F i)ᶜ.filter (fun e => d i e = true)
    obtain ⟨X,hX,hsub,hn⟩ := free_correction (g := g) R (S ∪ F i)
      (disjoint_left.mpr fun _ h => mem_compl.mp (mem_filter.mp h).1)
      (odd_connection _ _ fun f h u v _ _ => hf i f h u v)
    refine ⟨X,hn,?_⟩
    intro e he
    cases h : d i e
    · have hn : e ∉ X := by
        intro heX
        exact (mem_union.mp (hsub heX)).elim (fun hr => by simpa [h] using (mem_filter.mp hr).2) he
      simp [hn]
    · exact decide_eq_true (hX (mem_filter.mpr ⟨mem_compl.mpr he,h⟩))
  choose X he hx' using hx
  refine ⟨X,he,?_⟩
  intro e heS
  by_cases h : e ∈ F false
  · have h' : e ∉ F true := by
      intro ht
      have hs := hc e
      rw [copies,Fintype.sum_bool,if_pos ht,if_pos h] at hs
      omega
    exact ⟨true,hx' true e (by simp [h',heS])⟩
  exact ⟨false,hx' false e (by simp [h,heS])⟩

#print axioms two_even_choices

end RailBridge
