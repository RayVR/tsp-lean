import BundleCover
import FourTriangleRepairs
import TriangleDistinct

/-!
# The exterior list from a cubic graph

The matching list gives a uniform odd pair at each label. Four
disjoint choices of repairs connect each row. Doubling a side
keeps its parity, so all the pairs retain their frequencies.
-/

namespace RailBridge.Bundle

open Finset CutParityLaw CutParityLaw.Triangles Subdivision
noncomputable section
local notation "𝔽" => ZMod 2

private theorem four_repeats {X : Type} [Fintype X] [Nonempty X] {t : X → Pattern}
    (h : Projects (fun _ => 1 / (Fintype.card X : ℝ)) t (corner 0)) :
    Projects (fun _ : (Bool × Bool) × X => 1 / (Fintype.card ((Bool × Bool) × X) : ℝ))
      (fun y => t y.2) (corner 0) := by
  intro s b
  rw [Fintype.sum_prod_type,sum_comm,← h s b]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul]
  by_cases hx : t x = (s,b)
  · simp only [hx,if_true,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  simp [hx]

private theorem cost {X : Type} [Fintype X] [Nonempty X]
    (o : X → Bool) (d : Bool × Bool → X → Prop) [∀ b x, Decidable (d b x)]
    (ho : (∑ x, if o x then 1 / (Fintype.card X : ℝ) else 0) = 1/2)
    (hd : (∑ b, ∑ x, if d b x then 1 / (Fintype.card X : ℝ) else 0) / 4 ≤ 1/12) :
    3 * (∑ y : (Bool × Bool) × X,
      ((if o y.2 then 1 else 0) + 2 * (if d y.1 y.2 then 1 else 0)) : ℕ) ≤
      2 * Fintype.card ((Bool × Bool) × X) := by
  let C (y : (Bool × Bool) × X) : ℕ :=
    (if o y.2 then 1 else 0) + 2 * (if d y.1 y.2 then 1 else 0)
  have hx : (0 : ℝ) < Fintype.card X := by positivity
  have he : ((∑ y, C y : ℕ) : ℝ) / Fintype.card X =
      4 * (1/2 : ℝ) + 2 * ∑ b, ∑ x, if d b x then 1 / (Fintype.card X : ℝ) else 0 := by
    rw [← ho]
    simp only [C,Nat.cast_sum,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_mul,
      Nat.cast_ofNat,Fintype.sum_prod_type,sum_add_distrib,← mul_sum,sum_const,card_univ,
      Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,add_div,mul_div_assoc,
      sum_div,ite_div,zero_div]
    ring
  have h : ((∑ y, C y : ℕ) : ℝ) / Fintype.card X ≤ 8/3 := by linarith
  have hh := (div_le_iff₀ hx).mp h
  change 3 * (∑ y, C y) ≤ _
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  have hc : 3 * ((∑ y, C y : ℕ) : ℝ) ≤ 2 * (2 * 2 * (Fintype.card X : ℝ)) := by linarith
  exact_mod_cast hc

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

/-- One exterior list serves all choices of the two intervals at each label. -/
theorem exterior (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hsize : 3 < Fintype.card I) :
    ∃ (k : ℕ), 0 < k ∧ ∃ (J : Type) (_ : Fintype J) (c : J → I × Bool → ℕ),
      Fintype.card J = 3*k ∧ UniformPairs R c ∧
      (∀ j, Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < c j p)) ∧
      (∀ j p, c j p ≤ 2) ∧ ∀ p, ∑ j, c j p ≤ 2*k := by
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k,hk,D,hd,hfreq⟩ := exists_matching_cover R hR
    (four_of_min_cut htri h3 (by decide)) htri
  have hdist := distinct_marks hR htri h3 hsize hd
  let X := Fin (3*k) × (I → Bool)
  let J := (Bool × Bool) × X
  let r : X → I × Bool := fun _ => (Classical.arbitrary I,false)
  obtain ⟨H,hH,hno,huse⟩ := protected_triangle_law htri hk hd hfreq h3 r r
  let o (x : X) (p) := oddBit R (D x.1) x.2 p
  let c (y : J) (p : I × Bool) : ℕ :=
    (if o y.2 p then 1 else 0) + 2 * (if p ∈ H y.1 y.2 then 1 else 0)
  let m := 4 * k * Fintype.card (I → Bool)
  have hm : Fintype.card J = 3*m := by
    simp only [J,X,m,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    ring
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by
    unfold X
    rw [Fintype.card_prod,Fintype.card_fin]
    positivity)
  refine ⟨m,by unfold m; positivity,J,inferInstance,c,hm,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨t,ht,hp⟩ := uniform_ports hk htri hd hfreq hdist i
    refine ⟨_,four_repeats ht,?_⟩
    intro y s
    have he (p : I × Bool) : (c y p : 𝔽) = if o y.2 p then 1 else 0 := by
      simp [c,show (2 : 𝔽) = 0 by decide]
    have hr (p) : R.symm p = R (R p) := R.injective (by rw [R.apply_symm_apply,htri])
    rw [he,he,hr,hp,hp]
    cases s <;> exact ⟨rfl,rfl⟩
  · intro y
    refine connected_mono (hH y.1 y.2) ?_
    intro p hp
    rw [mem_filter]
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hp with h | h
    · have hh : o y.2 p = true := (mem_filter.mp h).2
      simp [c,hh]
    simp [c,h]
  · intro y p
    by_cases h : p ∈ H y.1 y.2
    · have hh : o y.2 p = false := (hno y.1 y.2 p h).1
      simp [c,h,hh]
    simp only [c,if_neg h]
    split <;> decide
  intro p
  have h := cost (fun x : X => o x p) (fun b x => p ∈ H b x)
    (balanced_mean hk _ (fun x => odd_compl _ _ _ _)) (huse p)
  change 3 * (∑ y, c y p) ≤ 2 * Fintype.card J at h
  rw [hm] at h
  omega

#print axioms exterior

end
end RailBridge.Bundle
