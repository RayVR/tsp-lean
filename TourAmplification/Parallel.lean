import TourAmplification.Bridge

/-!
# Three parallel copies

Two new vertices serve as common ends. Each link to a common end has
zero price and fractional weight two. Only the internal edges have a cost.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section

variable {V E : Type} [Fintype E]
    {g : E → V × V} {s t : V} {x w : E → ℝ} {d : ℕ} {L A B D : ℝ}

def parallel (g : E → V × V) (s t : V) :
    Fin 3 × (E ⊕ Bool) → (Fin 3 × V ⊕ Bool) × (Fin 3 × V ⊕ Bool)
  | (i,.inl e) => (.inl (i,(g e).1),.inl (i,(g e).2))
  | (i,.inr b) => (.inl (i,if b then t else s),.inr b)

def repeatOn (x : E → ℝ) (r : ℝ) (e : Fin 3 × (E ⊕ Bool)) :=
  Sum.elim x (fun _ => r) e.2

def part (f : Fin 3 × V ⊕ Bool → Bool) (i : Fin 3) : V → Bool :=
  fun a => f (.inl (i,a))

def contribution (g : E → V × V) (x : E → ℝ) (s t : V)
    (f : Fin 3 × V ⊕ Bool → Bool) (i : Fin 3) : ℝ :=
  mass g x (part f i) +
    ∑ b : Bool, if part f i (if b then t else s) ≠ f (.inr b) then 2 else 0

theorem mass_parallel (f : Fin 3 × V ⊕ Bool → Bool) :
    mass (parallel g s t) (repeatOn x 2) f = ∑ i, contribution g x s t f i := by
  simp [contribution,mass,part,parallel,repeatOn,Fintype.sum_prod_type,Fintype.sum_sum_type]

theorem Data.parallel (hd : Data d g x w L) (s t : V) :
    Data d (TourAmplification.parallel g s t) (repeatOn x 2) (repeatOn w 0) (3*L) := by
  constructor
  · rintro ⟨i,e|b⟩
    · simp [TourAmplification.parallel,hd.distinct]
    · simp [TourAmplification.parallel]
  · rintro ⟨i,e|b⟩
    · exact hd.pos e
    · exact (by norm_num : (0:ℝ) ≤ 2)
  · rintro ⟨i,e|b⟩
    · exact hd.cost e
    · exact le_rfl
  · rintro ⟨i,e|b⟩
    · exact hd.scale e
    · exact ⟨d*2, by simp [repeatOn]⟩
  · intro f
    rw [mass_parallel,Fin.sum_univ_three]
    have hp (i : Fin 3) : ∃ k : ℕ, Even k ∧ d * contribution g x s t f i = k := by
      unfold contribution
      simp only [Fintype.sum_bool,Bool.false_eq_true,if_false,if_true]
      have link (a b : Bool) : ∃ k : ℕ, Even k ∧ (d : ℝ) * (if a ≠ b then 2 else 0) = k := by
        split
        · exact ⟨2*d,even_two_mul d,by push_cast; ring⟩
        · exact ⟨0,Even.zero,by simp⟩
      exact add_scale (hd.parity _) (add_scale (link _ _) (link _ _))
    exact add_scale (add_scale (hp _) (hp _)) (hp _)
  · simp [Fintype.sum_prod_type,Fintype.sum_sum_type,repeatOn,hd.value]

private theorem contribution_low (hg : Segment d g x w s t L A B D)
    (f : Fin 3 × V ⊕ Bool → Bool) (i : Fin 3)
    (hl : contribution g x s t f i < 2) :
    part f i s = f (.inr false) ∧ part f i t = f (.inr true) ∧
      mass g x (part f i) ≤ contribution g x s t f i := by
  have hp := hg.nonneg (part f i)
  unfold contribution at *
  simp only [Fintype.sum_bool, Bool.false_eq_true,if_false,if_true] at *
  by_cases hs : part f i s = f (.inr false)
  · by_cases ht : part f i t = f (.inr true)
    · exact ⟨hs,ht,by simp [hs,ht]⟩
    simp [hs,ht] at hl
    linarith
  rw [if_pos hs] at hl
  split at hl <;> linarith

theorem Segment.cuts_parallel (hg : Segment d g x w s t L A B D)
    (f : Fin 3 × V ⊕ Bool → Bool) (hf : Nonconstant f) :
    2 ≤ mass (parallel g s t) (repeatOn x 2) f := by
  rw [mass_parallel]
  by_contra! hlt
  have low (i : Fin 3) : contribution g x s t f i < 2 := by
    refine lt_of_le_of_lt (single_le_sum (f := contribution g x s t f) ?_ (mem_univ i)) hlt
    exact fun j _ => add_nonneg (hg.nonneg _) (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hr := contribution_low hg f
  by_cases he : f (.inr false) = f (.inr true)
  · have hconst (a) : f a = f (.inr false) := by
      rcases a with ⟨i,b⟩|(_|_)
      · obtain ⟨hs,ht,hg'⟩ := hr i (low i)
        apply not_not.mp
        intro h
        have hn : Nonconstant (part f i) := ⟨b,s,fun hh => h (hh.trans hs)⟩
        have hcut := hg.cuts _ hn
        rw [if_pos (hs.trans (he.trans ht.symm))] at hcut
        exact not_le.mpr (low i) (hcut.trans hg')
      · rfl
      · exact he.symm
    obtain ⟨a,b,h⟩ := hf
    exact h ((hconst a).trans (hconst b).symm)
  have h1 (i : Fin 3) : 1 ≤ contribution g x s t f i := by
    obtain ⟨hs,ht,hg'⟩ := hr i (low i)
    have hn : part f i s ≠ part f i t := fun hc => he (hs.symm.trans (hc.trans ht))
    have hc := hg.cuts (part f i) ⟨s,t,hn⟩
    rw [if_neg hn] at hc
    exact hc.trans hg'
  rw [Fin.sum_univ_three] at hlt
  linarith [h1 0,h1 1,h1 2]

end
end TourAmplification
