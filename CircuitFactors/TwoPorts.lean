import CycleMidpoint.Signs
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Two ports with even interior parity
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- Two permitted cut edges extend an interior parity set to even degree on the shore. -/
theorem two_ports (hl : ∀ e, (g e).1 ≠ (g e).2)
    {F : Finset E} (b : V → Bool) (hb : ∀ e ∈ F, b (g e).1 ≠ b (g e).2)
    {A U : Finset V} (hu : U ⊆ A) (ha : Joins g F U) {B : Finset E}
    (hB : B ⊆ border g A) (hd : 3 ≤ B.card)
    (hk : ∀ v ∈ A, v ∉ U → Disjoint B (star g v)) :
    ∃ D : Finset E, D ∩ border g A ⊆ B ∧ (D ∩ border g A).card = 2 ∧
      Even (D ∩ inside g A).card ∧ (∀ v ∈ A, Even (D ∩ star g v).card) ∧
      D ⊆ inside g A ∪ border g A ∧ D ∩ inside g A ⊆ F := by
  let tipA (e : E) : V := if (g e).1 ∈ A then (g e).1 else (g e).2
  have htip_mem {e : E} (he : e ∈ border g A) : tipA e ∈ A := by
    rw [mem_border] at he
    by_cases h₁ : (g e).1 ∈ A
    · simp [tipA, h₁]
    · have h₂ : (g e).2 ∈ A := by
        by_contra hn
        exact he (iff_of_false h₁ hn)
      simp [tipA, h₁, h₂]
  have hstar_tip {e : E} (he : e ∈ border g A) {v : V} (hv : v ∈ A) :
      e ∈ star g v ↔ tipA e = v := by
    rw [mem_border] at he
    by_cases h₁ : (g e).1 ∈ A
    · have h₂ : (g e).2 ∉ A := fun h => he (iff_of_true h₁ h)
      have h₂v : (g e).2 ≠ v := fun h => h₂ (h ▸ hv)
      simp [star, tipA, h₁, h₂v]
    · have h₂ : (g e).2 ∈ A := by
        by_contra hn
        exact he (iff_of_false h₁ hn)
      have h₁v : (g e).1 ≠ v := fun h => h₁ (h ▸ hv)
      simp [star, tipA, h₁, h₁v]
  have hcard : Fintype.card Bool < Fintype.card ↥B := by
    simp only [Fintype.card_bool, Fintype.card_coe]
    omega
  obtain ⟨a, c, hac, hcolor⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun e : ↥B => b (tipA e.val)) hcard
  have haB : a.val ∈ border g A := hB a.property
  have hcB : c.val ∈ border g A := hB c.property
  have hac' : a.val ≠ c.val := fun h => hac (Subtype.ext h)
  let x := tipA a.val
  let y := tipA c.val
  have hloc {e} (he : e ∈ B) : tipA e ∈ U := by
    have heA := htip_mem (hB he)
    by_contra h
    exact disjoint_left.mp (hk _ heA h) he ((hstar_tip (hB he) heA).mpr rfl)
  have hxy_color : b x = b y := hcolor
  let z : V → ZMod 2 := fun v =>
    (if v = x then 1 else 0) + if v = y then 1 else 0
  have hzmod {r s : ZMod 2} (h : decide (r = 0) = decide (s = 0)) : r = s := by
    fin_cases r <;> fin_cases s <;> simp_all
  have hcompatible : ∀ u, (∀ e ∈ F ∩ inside g U, Binary.diff g u e = 0) →
      ∑ w, z w * u w = 0 := by
    intro u hu
    have hxy : u x = u y := by
      apply hzmod
      apply ha x (hloc a.property) y (hloc c.property) (fun w => decide (u w = 0))
      intro e he
      have heu := hu e he
      rw [Binary.diff, sub_eq_zero] at heu
      simp [heu]
    simp only [z, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, if_true]
    rw [hxy]
    exact (by decide : ∀ t : ZMod 2, t + t = 0) (u y)
  obtain ⟨C, hC', hmarks⟩ :=
    CycleMidpoint.exists_marked_subset (g := g) (C := F ∩ inside g U) z hcompatible
  have hCF : C ⊆ F := hC'.trans inter_subset_left
  have hC : C ⊆ inside g A := by
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_inter.mp (hC' he)).2
    exact mem_inside.mpr ⟨hu h₁,hu h₂⟩
  let f : V → ZMod 2 := fun v => ((b v).toNat : ZMod 2)
  have hf (e : E) (he : e ∈ C) : f (g e).1 + f (g e).2 = 1 := by
    have hne := hb e (hCF he)
    cases h₁ : b (g e).1 <;> cases h₂ : b (g e).2 <;>
      simp [f, h₁, h₂] at hne ⊢
  have hleft : (∑ e ∈ C, (f (g e).1 + f (g e).2)) = (C.card : ZMod 2) := by
    rw [sum_congr rfl hf, sum_const, nsmul_eq_mul, mul_one]
  have hright : ∑ w, z w * f w = 0 := by
    simp only [z, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, if_true]
    have hfxy : f x = f y := congrArg (fun t : Bool => ((t.toNat : ℕ) : ZMod 2)) hxy_color
    rw [hfxy]
    exact (by decide : ∀ t : ZMod 2, t + t = 0) (f y)
  have hCeven : Even C.card := by
    apply ZMod.eq_zero_iff_even.mp
    have hm := hmarks f
    rw [hleft, hright] at hm
    exact hm
  let P : Finset E := {a.val, c.val}
  let D : Finset E := C ∪ P
  have hPcard : P.card = 2 := card_pair hac'
  have hPB : P ⊆ B := by
    intro e he
    simp only [P, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact a.property
    · exact c.property
  have hPborder : P ⊆ border g A := hPB.trans hB
  have hdisj : Disjoint (inside g A) (border g A) := by
    apply disjoint_left.mpr
    intro e heI heB
    exact mem_border.mp heB (iff_of_true (mem_inside.mp heI).1 (mem_inside.mp heI).2)
  have hCP : Disjoint C P := hdisj.mono hC hPborder
  have hDborder : D ∩ border g A = P := by
    ext e
    simp only [mem_inter, D, mem_union]
    constructor
    · rintro ⟨heD, heB⟩
      rcases heD with heC | heP
      · exact (disjoint_left.mp (hdisj.mono hC (Subset.refl _)) heC heB).elim
      · exact heP
    · intro heP
      exact ⟨Or.inr heP, hPborder heP⟩
  have hDinside : D ∩ inside g A = C := by
    ext e
    simp only [mem_inter, D, mem_union]
    constructor
    · rintro ⟨heD, heI⟩
      rcases heD with heC | heP
      · exact heC
      · exact (disjoint_left.mp (hdisj.symm.mono hPborder (Subset.refl _)) heP heI).elim
    · intro heC
      exact ⟨Or.inl heC, hC heC⟩
  refine ⟨D, hDborder.symm ▸ hPB, by rw [hDborder, hPcard],
    hDinside.symm ▸ hCeven, ?_, union_subset_union hC hPborder, hDinside.symm ▸ hCF⟩
  intro v hv
  have hPpar : ((P ∩ star g v).card : ZMod 2) = z v := by
    rw [← filter_mem_eq_inter]
    calc
      ((P.filter fun e => e ∈ star g v).card : ZMod 2) =
          ∑ e ∈ P, if e ∈ star g v then 1 else 0 :=
        natCast_card_filter _ _
      _ = (if a.val ∈ star g v then 1 else 0) +
          if c.val ∈ star g v then 1 else 0 := by
        rw [show P = {a.val, c.val} from rfl, sum_pair hac']
      _ = z v := by
        simp [z, hstar_tip haB hv, hstar_tip hcB hv, x, y, eq_comm]
  have hDstar : D ∩ star g v = (C ∩ star g v) ∪ (P ∩ star g v) := by
    ext e
    simp only [mem_inter, D, mem_union]
    tauto
  have hstar_disj : Disjoint (C ∩ star g v) (P ∩ star g v) :=
    hCP.mono inter_subset_left inter_subset_left
  apply ZMod.eq_zero_iff_even.mp
  rw [hDstar, card_union_of_disjoint hstar_disj, Nat.cast_add,
    hmarks.parity hl v, hPpar]
  exact (by decide : ∀ t : ZMod 2, t + t = 0) (z v)

#print axioms two_ports

end
end RailBridge.Paired
