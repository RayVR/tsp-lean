import TurnLabels

/-!
# Common boundaries on the turns

A set of turns has even size in each component of a color if and
only if an edge subset of that color and the free edges has it as
boundary. Count the possible last vertices of common boundaries
in a fixed order. Each possible last vertex contributes one unit
to the dimension.
-/

namespace RailBridge.Paired
open Finset Uniform Module
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : E → V × V} {P : Finset E} {x : E → Bool}

/-- Each color can use free edges. The two edge sets need the
same odd vertices. They can use the same free edge. -/
theorem joint_boundary_iff (z : V → ZMod 2) :
    (∀ b (f : V → ZMod 2), (∀ e, e ∉ P ∨ x e = b → f (G e).1 = f (G e).2) →
      ∑ v, z v * f v = 0) ↔
    (∀ b, ∃ a : E → ZMod 2, (∀ e ∈ P, x e ≠ b → a e = 0) ∧
      ∀ f, (∑ e, a e * Binary.diff G f e) = ∑ v, z v * f v) := by
  constructor
  · intro h b
    obtain ⟨a,ha,hf⟩ := marked_boundary (g := G) (P \ color x b) z (by
      intro f hf
      apply h b f
      intro e he
      apply sub_eq_zero.mp
      apply hf
      simp [color]
      tauto)
    exact ⟨a,fun e he hn => ha e (by simp [color,he,hn]),hf⟩
  intro h b f hf
  obtain ⟨a,ha,hh⟩ := h b
  rw [← hh]
  apply sum_eq_zero
  intro e _
  by_cases h : e ∉ P ∨ x e = b
  · simp [Binary.diff,hf e h]
  push_neg at h
  rw [ha e h.1 h.2,zero_mul]

/-- The possible last nonzero positions give coordinates for the space.
Each assignment on these positions extends to a vector of the space. -/
theorem last_positions {r : V → ℕ} (hr : Function.Injective r)
    (U : Submodule (ZMod 2) (V → ZMod 2)) :
    ∃ A : Finset V, A.card = finrank (ZMod 2) U ∧
      (∀ v, v ∈ A ↔ ∃ z ∈ U, z v ≠ 0 ∧ ∀ u, z u ≠ 0 → r u ≤ r v) ∧
      ∀ p : V → ZMod 2, ∃ z ∈ U, ∀ v ∈ A, z v = p v := by
  classical
  let A := univ.filter fun v => ∃ z ∈ U, z v ≠ 0 ∧ ∀ u, z u ≠ 0 → r u ≤ r v
  have hA (v) : v ∈ A ↔ ∃ z ∈ U, z v ≠ 0 ∧ ∀ u, z u ≠ 0 → r u ≤ r v := by simp [A]
  have hlo : A.card ≤ finrank (ZMod 2) U := by
    choose z hz hn ht using fun v : A => (hA v).mp v.property
    let f (i : A) : U := ⟨z i,hz i⟩
    have hi : LinearIndependent (ZMod 2) f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      apply Classical.byContradiction
      intro hj
      let S := univ.filter fun i => c i ≠ 0
      obtain ⟨i,hi,hmax⟩ := exists_max_image S (fun k : A => r k) ⟨j,by simp [S,hj]⟩
      let L := (LinearMap.proj i.val : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2).comp U.subtype
      have hval := congrArg L hc
      rw [map_sum,map_zero,sum_eq_single_of_mem i (mem_univ i)] at hval
      · rw [map_smul,smul_eq_mul] at hval
        exact (mul_ne_zero (mem_filter.mp hi).2 (hn i)) hval
      intro k _ hki
      by_cases hk : c k = 0
      · simp [hk]
      have hle : r k.val ≤ r i.val := hmax k (by simp [S,hk])
      have hk' : z k i.val = 0 :=
        by_contra fun hne => hki (Subtype.ext (hr (le_antisymm hle (ht k i.val hne))))
      rw [map_smul,show L (f k) = 0 from hk',smul_zero]
    simpa using hi.fintype_card_le_finrank
  let L := (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun v : A => v.val)).comp U.subtype
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro f hf
    ext v
    change f.val v = 0
    apply Classical.byContradiction
    intro hv
    let S := univ.filter fun i => f.val i ≠ 0
    obtain ⟨i,hi,hmax⟩ := exists_max_image S r ⟨v,by simp [S,hv]⟩
    have hne := (mem_filter.mp hi).2
    have hi' : i ∈ A := (hA i).mpr
      ⟨f.val,f.property,hne,fun u hu => hmax u (by simp [S,hu])⟩
    exact hne (congrFun hf ⟨i,hi'⟩)
  have heq : A.card = finrank (ZMod 2) U :=
    le_antisymm hlo (by simpa using LinearMap.finrank_le_finrank_of_injective hi)
  refine ⟨A,heq,hA,fun p => ?_⟩
  have hdim : finrank (ZMod 2) U = finrank (ZMod 2) (A → ZMod 2) := by simp [heq]
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    hi (fun v : A => p v.val)
  exact ⟨z.val,z.property,fun v hv => congrFun hz ⟨v,hv⟩⟩


variable [DecidableEq V] [Nonempty V]

/-- For one order, count each vertex that can be last in a common
boundary on T. The repair count plus this count does not change
when the reversal has no turns off T. -/
theorem turn_counts (hall : Connected G univ) (T : Finset V)
    {r : V → ℕ} (hr : Function.Injective r) :
    ∃ A : (E → Bool) → Finset E → Finset V,
      (∀ x P v, v ∈ A x P ↔ ∃ z : V → ZMod 2, z v ≠ 0 ∧
        (∀ u, z u ≠ 0 → u ∈ T ∧ r u ≤ r v) ∧
        ∀ b, ∃ a : E → ZMod 2, (∀ e ∈ P, x e ≠ b → a e = 0) ∧
          ∀ f, (∑ e, a e * Binary.diff G f e) = ∑ u, z u * f u) ∧
      (∀ x, Antitone (A x)) ∧
      (T = univ → ∀ x P, (∑ b, repairRank G (color x b) P) + (A x P).card + 1 =
        Fintype.card V) ∧
      ∀ x y (σ : V → Bool), (∀ v ∉ T, ∀ e ∈ star G v, y e = (x e != σ v)) →
        ∀ P, (∑ b, repairRank G (color x b) P) + (A x P).card =
          (∑ b, repairRank G (color y b) P) + (A y P).card := by
  choose U hu hfull heq using fun P => turn_rank hall P T
  choose A ha hm _ using fun x P => last_positions hr (U P x)
  refine ⟨A,fun x P v => ?_,fun x P Q hpq v hv => ?_,fun hT x P => ?_,fun x y σ hs P => ?_⟩
  · rw [hm]
    simp only [hu,joint_boundary_iff]
    constructor
    · rintro ⟨z,⟨hz,hf⟩,hne,hlt⟩
      exact ⟨z,hne,fun u h => ⟨by_contra fun hn => h (hz u hn),hlt u h⟩,hf⟩
    rintro ⟨z,hne,hlt,hf⟩
    exact ⟨z,⟨fun v hv => by_contra fun hn => hv (hlt v hn).1,hf⟩,hne,fun u h => (hlt u h).2⟩
  · obtain ⟨z,hz,hne,hlt⟩ := (hm x Q v).mp hv
    obtain ⟨ht,hf⟩ := (hu Q x z).mp hz
    refine (hm x P v).mpr ⟨z,(hu P x z).mpr ⟨ht,?_⟩,hne,hlt⟩
    exact fun b f h => hf b f (fun e he => h e (he.imp_left (mt (@hpq e))))
  · rw [ha]
    exact hfull P hT x
  rw [ha,ha]
  exact heq P x y σ hs

#print axioms joint_boundary_iff
#print axioms last_positions
#print axioms turn_counts
end
end RailBridge.Paired
