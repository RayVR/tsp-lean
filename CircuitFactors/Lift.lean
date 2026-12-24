import CycleMidpoint.Signs

/-!
# Edge parity from paired contacts on each circuit
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {P : Finset (Finset E)} {B : Finset V}

/-- Give each circuit the prescribed odd vertices. The union has even degree. -/
theorem circuit_lift [Fintype V] (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ A ∈ P, CycleMidpoint.Circuit g A)
    (hd : (P : Set (Finset E)).PairwiseDisjoint id)
    (hv : ∀ v, (P.filter fun A => v ∈ CycleMidpoint.vertices g A).card = 2)
    (hp : ∀ A ∈ P, Even (B ∩ CycleMidpoint.vertices g A).card) :
    ∃ D : Finset E, EvenState g D ∧
      ∀ A ∈ P, ∀ v ∈ B ∩ CycleMidpoint.vertices g A,
        (D ∩ (A ∩ star g v)).card = 1 := by
  let z : Finset E → V → ZMod 2 := fun A w =>
    if w ∈ B ∩ CycleMidpoint.vertices g A then 1 else 0
  have hcompatible (A : Finset E) (hA : A ∈ P) :
      ∀ u, (∀ e ∈ A, Binary.diff g u e = 0) →
        ∑ w, z A w * u w = 0 := by
    intro u hu
    obtain ⟨e,he⟩ := (hc A hA).ne
    have hconst : ∀ w ∈ CycleMidpoint.vertices g A, u w = u (g e).1 := by
      intro w hw
      apply (hc A hA).constant u _ hw (CycleMidpoint.ends_mem (g := g) he).1
      intro d hd
      exact sub_eq_zero.mp (hu d hd)
    simp only [z,ite_mul,one_mul,zero_mul,sum_ite,sum_const_zero,add_zero]
    have hfilter : (univ.filter fun w => w ∈ B ∩ CycleMidpoint.vertices g A) =
        B ∩ CycleMidpoint.vertices g A := by ext; simp
    rw [hfilter,sum_congr rfl (fun w hw => hconst w (mem_inter.mp hw).2)]
    rw [sum_const,nsmul_eq_mul]
    exact mul_eq_zero_of_left
      ((ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mpr
        (even_iff_two_dvd.mp (hp A hA))) _
  have hchoice : ∀ A, ∃ C : Finset E, A ∈ P →
      C ⊆ A ∧ CycleMidpoint.HasMarks g C (z A) := by
    intro A
    by_cases hA : A ∈ P
    · obtain ⟨C,hCA,hmarks⟩ :=
        CycleMidpoint.exists_marked_subset (g := g) (C := A) (z A)
          (hcompatible A hA)
      exact ⟨C,fun _ => ⟨hCA,hmarks⟩⟩
    · exact ⟨∅,fun h => (hA h).elim⟩
  choose C hC using hchoice
  have hCA : ∀ A ∈ P, C A ⊆ A := fun A hA => (hC A hA).1
  have hmarks : ∀ A ∈ P, CycleMidpoint.HasMarks g (C A) (z A) :=
    fun A hA => (hC A hA).2
  let D := P.biUnion C
  have hCdisj : (P : Set (Finset E)).PairwiseDisjoint C := by
    intro A hA Q hQ hne
    exact (hd hA hQ hne).mono (hCA A hA) (hCA Q hQ)
  refine ⟨D,?_,?_⟩
  · intro f
    change (∑ e ∈ P.biUnion C, (f (g e).1 + f (g e).2)) = 0
    rw [sum_biUnion hCdisj]
    rw [sum_congr rfl (fun A hA => hmarks A hA f)]
    rw [sum_comm]
    apply sum_eq_zero
    intro w _
    by_cases hw : w ∈ B
    · have hsum : (∑ A ∈ P, z A w) = 0 := by
        simp only [z,mem_inter,hw,true_and,Finset.sum_boole,filter_mem_eq_inter,
          univ_inter,Nat.cast_id,hv]
        decide
      rw [← sum_mul,hsum,zero_mul]
    · simp [z,hw]
  · intro A hA v hvA
    have hlocal : D ∩ (A ∩ star g v) = C A ∩ star g v := by
      ext e
      simp only [mem_inter,mem_biUnion,D]
      constructor
      · rintro ⟨⟨Q,hQ,heQ⟩,heA,hev⟩
        have hQA : Q = A := by
          by_cases heq : Q = A
          · exact heq
          · exact (disjoint_left.mp (hd hQ hA heq) (hCA Q hQ heQ) heA).elim
        subst Q
        exact ⟨heQ,hev⟩
      · rintro ⟨heC,hev⟩
        exact ⟨⟨A,hA,heC⟩,hCA A hA heC,hev⟩
    rw [hlocal]
    have hparity := (hmarks A hA).parity hl v
    have hle := card_le_card
      (inter_subset_inter (hCA A hA) (Subset.refl (star g v)))
    rw [(hc A hA).degree hl (mem_inter.mp hvA).2] at hle
    have hz : z A v = 1 := by
      change (if v ∈ B ∩ CycleMidpoint.vertices g A then 1 else 0) = 1
      rw [if_pos hvA]
    rw [hz] at hparity
    have hn0 : (C A ∩ star g v).card ≠ 0 := by
      intro hzero
      rw [hzero] at hparity
      norm_num at hparity
    have hn2 : (C A ∩ star g v).card ≠ 2 := by
      intro htwo
      rw [htwo,show ((2 : ℕ) : ZMod 2) = 0 by decide] at hparity
      exact zero_ne_one hparity
    omega

#print axioms circuit_lift

end
end RailBridge.Paired
