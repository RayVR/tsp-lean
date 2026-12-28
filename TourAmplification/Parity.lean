import TourAmplification.Parallel

/-!
# A lower bound for every closed walk on the three branches
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section

variable {V E : Type} [Fintype E]
    {g : E → V × V} {s t : V} {x w : E → ℝ} {d : ℕ} {L A B D : ℝ}

variable {m : Fin 3 × (E ⊕ Bool) → ℕ}

def localCount (m : Fin 3 × (E ⊕ Bool) → ℕ) (i : Fin 3) (e : E) :=
  m (i, .inl e)

private def localTest (s : V) (i : Fin 3) (a : V → Bool) : Fin 3 × V ⊕ Bool → Bool
  | .inl (j,x) => if j = i then a x else a s
  | .inr _ => a s

private theorem local_cross (i : Fin 3) (a : V → Bool) :
    crossing (parallel g s t) m (localTest s i a) =
      crossing g (localCount m i) a + if a s = a t then 0 else m (i,.inr true) := by
  rw [crossing,Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ _)]
  · simp [Fintype.sum_sum_type,Fintype.sum_bool,parallel,localTest,crossing,localCount,eq_comm]
  intro j _ h
  simp [Fintype.sum_sum_type,parallel,localTest,h]

private theorem hub_parity (he : ∀ f, Even (crossing (parallel g s t) m f)) :
    Even (∑ i, m (i,.inr true)) := by
  let a : Fin 3 × V ⊕ Bool → Bool := Sum.elim (fun _ => false) id
  simpa [crossing,parallel,Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_bool,a]
    using he a

theorem part_walk (hs : Spans (parallel g s t) m)
    (he : ∀ f, Even (crossing (parallel g s t) m f)) (i : Fin 3) :
    Reaches g (localCount m i) s t ∧ Ends g (localCount m i) s t (m (i,.inr true) % 2) := by
  constructor
  · rintro a ⟨u,v,h⟩ ha
    have hn : Nonconstant (localTest s i a) :=
      ⟨.inl (i,u),.inl (i,v), by simpa [localTest] using h⟩
    have hh := hs _ hn
    rwa [local_cross,if_pos ha,add_zero] at hh
  intro a
  have hh := he (localTest s i a)
  rw [local_cross,Nat.even_iff] at hh
  split <;> split at hh <;> first | contradiction | omega

/-- At most two copies can have odd terminals. -/
theorem Segment.parallel_lower (hg : Segment d g x w s t L A B D)
    (hs : Spans (parallel g s t) m) (he : ∀ f, Even (crossing (parallel g s t) m f)) :
    A - D + 2 * min (A - D) B ≤ price (repeatOn w 0) m := by
  have hp (i : Fin 3) : (if m (i,.inr true) % 2 = 0 then A-D else B) ≤
      price w (localCount m i) := by
    obtain ⟨hi,hj⟩ := part_walk hs he i
    exact hg.closed_or_path (by omega) hi hj
  have lo (i : Fin 3) : min (A-D) B ≤ price w (localCount m i) :=
    le_trans (by split <;> [exact min_le_left _ _; exact min_le_right _ _]) (hp i)
  have hv : price (repeatOn w 0) m = ∑ i, price w (localCount m i) := by
    simp [price,Fintype.sum_prod_type,Fintype.sum_sum_type,repeatOn,localCount]
  rw [hv,Fin.sum_univ_three]
  have he' := hub_parity he
  rw [Fin.sum_univ_three,Nat.even_iff] at he'
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  by_cases hz : m (0,.inr true) % 2 = 0
  · rw [if_pos hz] at h0
    linarith only [h0,lo 1,lo 2]
  by_cases ho : m (1,.inr true) % 2 = 0
  · rw [if_pos ho] at h1
    linarith only [lo 0,h1,lo 2]
  rw [if_pos (show m (2,.inr true) % 2 = 0 from by omega)] at h2
  linarith only [lo 0,lo 1,h2]

#print axioms Segment.parallel_lower

end
end TourAmplification
