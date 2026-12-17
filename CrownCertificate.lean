import CrownPerimeter
import FiberComplements

/-!
# Oriented cuts for a crown

The inner sides are the diameters. The outer sides are the
complements of the individual cells.
-/

namespace Crown
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {f : V → Cell k}

theorem card_cells (k : ℕ) : Fintype.card (Cell k) = 4 * k := by
  simp [Cell]
  omega

omit [DecidableEq V] in
private theorem large_pair (hk : 2 ≤ k) (hf : Function.Surjective f) (i : Fin (2*k)) :
    LargeSide (univ.filter fun v => (f v).1 = i) := by
  obtain ⟨a,ha⟩ := hf (i,true)
  obtain ⟨b,hb⟩ := hf (i,false)
  haveI : Nontrivial (Fin (2*k)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨d,hd⟩ := hf (j,true)
  refine ⟨one_lt_card.mpr ⟨a,by simp [ha],b,by simp [hb],?_⟩,?_⟩
  · rintro rfl
    simp [ha] at hb
  · intro heq
    have h : d ∈ univ.filter (fun v => (f v).1 = i) := by rw [heq]; exact mem_univ d
    simp [hd,hj] at h

private theorem price_formula (a b : Cell k) :
    price a b = rest a b +
      ((2*(k : ℝ)-3) * (if a.1 = b.1 then 0 else 2) +
       (2*(k : ℝ)-2) * (if a = b then 0 else 2)) / 2 := by
  by_cases hab : a.1 = b.1
  · by_cases h : a.2 = b.2
    · rw [Prod.ext hab h]
      simp [price,rest]
    · have hn : a ≠ b := fun e => h (congrArg Prod.snd e)
      simp [price,rest,hab,h,hn]
  · have hn : a ≠ b := fun e => hab (congrArg Prod.fst e)
    simp [price,rest,hab,hn]
    ring

theorem certificate (hk : 2 ≤ k) (hf : Function.Surjective f) :
    ∃ (S : Fin (2*k) ⊕ Cell k → Finset V) (w : Fin (2*k) ⊕ Cell k → ℝ),
      OrientedBound S w (fun a b => rest (f a) (f b)) (fun a b => price (f a) (f b)) ∧
        (∑ j, w j) = base k := by
  let S : Fin (2*k) ⊕ Cell k → Finset V := Sum.elim
    (fun i => univ.filter fun v => (f v).1 = i)
    (fun j => (univ.filter fun v => f v = j)ᶜ)
  let w : Fin (2*k) ⊕ Cell k → ℝ := Sum.elim
    (fun _ => 2*(k : ℝ)-3) (fun _ => 2*(k : ℝ)-2)
  refine ⟨S,w,⟨?_,?_,fun a b => rest_nonneg _ _,?_,?_⟩,?_⟩
  · rintro (i|j)
    · exact large_pair hk hf i
    · exact large_complement (by rw [card_cells]; omega) hf j
  · have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
    rintro (i|j) <;> simp [w] <;> linarith
  · intro a b
    rw [Fintype.sum_sum_type]
    simp only [S,w,Sum.elim_inl,Sum.elim_inr,delta_complement,← mul_sum]
    rw [fiber_delta_sum (fun v => (f v).1),fiber_delta_sum f]
    exact price_formula (f a) (f b)
  · intro v a b _
    rw [Fintype.sum_sum_type]
    simp only [S,w,Sum.elim_inl,Sum.elim_inr,signTurn_complement,← mul_sum,
      sum_neg_distrib,mul_neg,← sub_eq_add_neg]
    rw [fiber_sign_sum (fun v => (f v).1),fiber_sign_sum f]
    exact perimeter (f v) (f a) (f b)
  · rw [Fintype.sum_sum_type]
    simp only [w,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,card_cells,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,base]
    ring

#print axioms certificate
end
end Crown
