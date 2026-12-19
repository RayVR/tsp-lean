import JointRankLaw

/-!
# Connected repairs for parity masks

A parity mask uses one copy of each selected edge. A repair can add two copies of an
unselected edge. The joint rank inequalities characterize distributions with a
maximum mean edge load of two thirds.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E]

/-- A repair law preserves each parity mask and connects each multigraph. -/
def ParityRepairLaw (ends : E → V × V) (S : I → Finset E) (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
  ∃ (J : Type) (_ : Fintype J) (z : J → ℝ) (m : J → I → E → ℕ),
    (∀ j, 0 ≤ z j) ∧ (∑ j, z j = 1) ∧
    (∀ j i e, m j i e ≤ 2) ∧
    (∀ j i e, Odd (m j i e) ↔ e ∈ S i) ∧
    (∀ j i, Connected ends (univ.filter fun e => 0 < m j i e)) ∧
    ∀ e, (∑ j, z j * ∑ i, p i * (m j i e : ℝ)) ≤ 2 / 3

omit [Fintype E] in
private theorem mask_value {S : Finset E} {m : E → ℕ}
    (hm : ∀ e, m e ≤ 2) (hp : ∀ e, Odd (m e) ↔ e ∈ S) (e : E) :
    (m e : ℝ) = (if e ∈ S then 1 else 0) + 2 * (if m e = 2 then 1 else 0) := by
  specialize hm e
  specialize hp e
  by_cases he : e ∈ S
  · obtain ⟨k,hk⟩ := hp.mpr he
    have hme : m e = 1 := by omega
    simp [he,hme]
  · have hnot : ¬Odd (m e) := mt hp.mp he
    have hne : m e ≠ 1 := by
      intro hme
      apply hnot
      exact ⟨0,by omega⟩
    have hcases : m e = 0 ∨ m e = 2 := by omega
    rcases hcases with hzero | htwo
    · simp [he,hzero]
    · simp [he,htwo]

/-- The partition inequalities are equivalent to a connected parity repair law. -/
theorem parity_repairs_iff (ends : E → V × V) (S : I → Finset E) (p : I → ℝ)
    (hall : Connected ends univ)
    (hhalf : ∀ e, (∑ i, if e ∈ S i then p i else 0) = 1 / 2) :
    ((∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      PartitionBounds (fun _ : I => ends) S p (fun _ => 1 / 12)) ↔
      ParityRepairLaw ends S p := by
  classical
  constructor
  · rintro ⟨hp,hp1,h⟩
    obtain ⟨J,hJ,z,F,hz,hz1,hconn,huse⟩ :=
      (joint_rank_iff (ends := fun _ : I => ends) (S := S) (p := p)
        (b := fun _ => 1 / 12) (fun _ => hall) hp).mp h
    let m : J → I → E → ℕ := fun j i e =>
      if e ∈ S i then 1 else if e ∈ F j i then 2 else 0
    refine ⟨hp,hp1,J,hJ,z,m,hz,hz1,?_,?_,?_,?_⟩
    · intro j i e
      by_cases hs : e ∈ S i <;> by_cases hf : e ∈ F j i <;>
        simp [m,hs,hf]
    · intro j i e
      by_cases he : e ∈ S i
      · simp [m,he,Odd]
      · constructor
        · intro ho
          rcases ho with ⟨k,hk⟩
          simp [m,he] at hk
          by_cases hf : e ∈ F j i
          · simp [hf] at hk
          · simp [hf] at hk
        intro hmem
        exact (he hmem).elim
    · intro j i
      apply connected_mono (hconn j i)
      intro e he
      simp only [mem_union] at he
      simp only [mem_filter,mem_univ,true_and,m]
      rcases he with he | he
      · simp [he]
      by_cases hs : e ∈ S i
      · simp [hs]
      simp [hs,he]
    · intro e
      have hm (j : J) :
          (∑ i, p i * (m j i e : ℝ)) ≤
            (∑ i, if e ∈ S i then p i else 0) + 2 * Use p (F j) e := by
        unfold Use
        rw [mul_sum,← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        simp only [m]
        by_cases hs : e ∈ S i
        · by_cases hf : e ∈ F j i
          · simp [m,hs,hf]
            nlinarith [hp i]
          · simp [m,hs,hf]
        by_cases hf : e ∈ F j i
        · simp [m,hs,hf]
          nlinarith
        simp [m,hs,hf]
      calc
        (∑ j, z j * ∑ i, p i * (m j i e : ℝ))
            ≤ ∑ j, z j * ((∑ i, if e ∈ S i then p i else 0) +
                2 * Use p (F j) e) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j) (hz j)
        _ = 1 / 2 + 2 * (∑ j, z j * Use p (F j) e) := by
          rw [hhalf e]
          simp_rw [mul_add,← mul_assoc]
          rw [sum_add_distrib,← sum_mul,hz1,one_mul]
          congr 1
          rw [mul_comm 2 (∑ j, z j * Use p (F j) e),sum_mul]
          exact sum_congr rfl fun j _ => by ring
        _ ≤ 1 / 2 + 2 * (1 / 12) := by gcongr; exact huse e
        _ = 2 / 3 := by norm_num
  · rintro ⟨hp,hp1,J,hJ,z,m,hz,hz1,hm,hpar,hconn,hmean⟩
    let F : J → I → Finset E := fun j i => univ.filter fun e => m j i e = 2
    refine ⟨hp,hp1,?_⟩
    apply (joint_rank_iff (ends := fun _ : I => ends) (S := S) (p := p)
      (b := fun _ => 1 / 12) (fun _ => hall) hp).mpr
    refine ⟨J,hJ,z,F,hz,hz1,?_,?_⟩
    · intro j i
      apply connected_mono (hconn j i)
      intro e he
      simp only [mem_filter,mem_univ,true_and] at he
      simp only [mem_union,F,mem_filter,mem_univ,true_and]
      have hv := mask_value (hm j i) (hpar j i) e
      by_cases hs : e ∈ S i
      · exact Or.inl hs
      right
      simp only [hs,if_false] at hv
      have hpos : 0 < (m j i e : ℝ) := by exact_mod_cast he
      have : m j i e = 2 := by
        have hnot : m j i e ≠ 1 := by
          intro hone
          have : Odd (m j i e) := ⟨0,by omega⟩
          exact hs ((hpar j i e).mp this)
        have hle := hm j i e
        omega
      exact this
    · intro e
      have hvalue (j : J) :
          (∑ i, p i * (m j i e : ℝ)) =
            (∑ i, if e ∈ S i then p i else 0) + 2 * Use p (F j) e := by
        unfold Use
        rw [mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [mask_value (hm j i) (hpar j i) e]
        simp only [F,mem_filter,mem_univ,true_and]
        by_cases hs : e ∈ S i <;> by_cases htwo : m j i e = 2 <;>
          simp [hs,htwo] <;> ring
      have heq :
          (∑ j, z j * ∑ i, p i * (m j i e : ℝ)) =
            1 / 2 + 2 * (∑ j, z j * Use p (F j) e) := by
        simp_rw [hvalue,hhalf e,mul_add,← mul_assoc]
        rw [sum_add_distrib,← sum_mul,hz1,one_mul]
        congr 1
        rw [mul_comm 2 (∑ j, z j * Use p (F j) e),sum_mul]
        exact sum_congr rfl fun j _ => by ring
      have hbound := hmean e
      rw [heq] at hbound
      linarith

#print axioms parity_repairs_iff

end
end RailBridge
