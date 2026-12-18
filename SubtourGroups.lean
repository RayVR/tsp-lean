import SupportClosure

/-!
# The cost of disjoint groups

Each group needs two units of cut weight.
Each vertex in no group can supply at most two units.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- Each omitted vertex can supply two units to the sum of the group cuts. -/
theorem subtour_group_upper (hx : SubtourFeasible x)
    {J : Type} [Fintype J] [DecidableEq J]
    (A : J → Finset V) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (f : V → V → ℝ) (hf : ∀ a b, 0 ≤ f a b)
    (hcross : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, 1 ≤ f a b) :
    (∑ j, cutWeight x (A j)) + 2 * ∑ j, ((A j).card : ℝ) ≤
      2 * Fintype.card V + 2 * objective f x := by
  classical
  let depth (v : V) := ∑ j, if v ∈ A j then 1 else 0
  let p (v : V) := if ∃ j, v ∈ A j then 0 else 1
  have hdepth (v : V) : depth v + p v = 1 := by
    by_cases hv : ∃ j, v ∈ A j
    · obtain ⟨i, hi⟩ := hv
      simp only [p, if_pos (show ∃ j, v ∈ A j from ⟨i, hi⟩), add_zero, depth]
      rw [sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        simp [disjoint_left.mp (hd i j (Ne.symm hji)) hi]
      · simp
    · push_neg at hv; simp [depth, p, hv]
  have hpoint (a b : V) : (∑ j, delta (A j) a b) ≤
      (p a : ℝ) + p b + 2 * f a b := by
    have hinc (j : J) : delta (A j) a b ≤
        ((if a ∈ A j then 1 else 0) + (if b ∈ A j then 1 else 0) : ℕ) := by
      by_cases ha : a ∈ A j <;> by_cases hb : b ∈ A j <;> simp [delta, ha, hb]
    have hs : (∑ j, delta (A j) a b) ≤ (depth a + depth b : ℕ) := by
      exact (sum_le_sum fun j _ ↦ hinc j).trans_eq (by simp [depth, sum_add_distrib])
    by_cases hp : p a + p b = 0
    · have hpa : p a = 0 := by omega
      have hpb : p b = 0 := by omega
      have hea : ∃ i, a ∈ A i := by
        by_contra! hnone
        simp [p, hnone] at hpa
      have heb : ∃ j, b ∈ A j := by
        by_contra! hnone
        simp [p, hnone] at hpb
      obtain ⟨i, hai⟩ := hea; obtain ⟨j, hbj⟩ := heb
      by_cases hij : i = j
      · subst j
        have hz : (∑ j, delta (A j) a b) = 0 := by
          apply sum_eq_zero
          intro j _
          by_cases hji : j = i
          · subst j; simp [delta, hai, hbj]
          · simp [delta, disjoint_left.mp (hd i j (Ne.symm hji)) hai,
              disjoint_left.mp (hd i j (Ne.symm hji)) hbj]
        rw [hz]
        rw [hpa, hpb]
        simp only [Nat.cast_zero, zero_add]
        exact mul_nonneg (by norm_num) (hf a b)
      · have hda : depth a = 1 := by
          have := hdepth a; omega
        have hdb : depth b = 1 := by
          have := hdepth b; omega
        rw [hpa, hpb]
        norm_num
        have hs' : (∑ j, delta (A j) a b) ≤ 2 := by simpa [hda, hdb] using hs
        linarith [hcross i j hij a hai b hbj]
    · have hdle : depth a + depth b ≤ p a + p b := by
        have ha := hdepth a; have hb := hdepth b; omega
      have hdle' : ((depth a + depth b : ℕ) : ℝ) ≤ (p a : ℝ) + p b := by
        push_cast; exact_mod_cast hdle
      exact hs.trans hdle' |>.trans (by linarith [hf a b])
  have hmono := objective_mono hx hpoint
  have hleft : objective (fun a b ↦ ∑ j, delta (A j) a b) x = ∑ j, cutWeight x (A j) := by
    rw [objective_sum]
    exact sum_congr rfl fun j _ ↦ objective_delta hx.symm (A j)
  have hright : objective (fun a b ↦ (p a : ℝ) + p b + 2 * f a b) x =
      2 * ∑ v, (p v : ℝ) + 2 * objective f x := by
    rw [objective_add, objective_potential hx.symm hx.row_sum, objective_mul]
  rw [hleft, hright] at hmono
  have hcount : (∑ v, p v) + ∑ j, (A j).card = Fintype.card V := by
    have ht := sum_congr (s₁ := univ) rfl (fun v _ ↦ hdepth v)
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ] at ht
    have heq : ∑ v, depth v = ∑ j, (A j).card := by
      simp_rw [depth]; rw [sum_comm]
      exact sum_congr rfl fun j _ ↦ by simp [← card_filter]
    rw [heq] at ht; omega
  have hc : (∑ v, (p v : ℝ)) + ∑ j, ((A j).card : ℝ) = Fintype.card V := by exact_mod_cast hcount
  linarith

/-- The cost plus the number of vertices in no group bounds the number of groups. -/
theorem subtour_group_cost (hx : SubtourFeasible x)
    {J : Type} [Fintype J] [DecidableEq J] (hJ : 2 ≤ Fintype.card J)
    (A : J → Finset V) (hne : ∀ j, (A j).Nonempty) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (f : V → V → ℝ) (hf : ∀ a b, 0 ≤ f a b)
    (hcross : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, 1 ≤ f a b) :
    (Fintype.card J : ℝ) + ∑ j, ((A j).card : ℝ) ≤ Fintype.card V + objective f x := by
  classical
  letI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hJ
  have hproper (j : J) : A j ≠ univ := by
    obtain ⟨i, hij⟩ := exists_ne j; obtain ⟨v, hv⟩ := hne i
    exact fun h ↦ disjoint_left.mp (hd i j hij) hv (h.symm ▸ mem_univ v)
  have hcuts : 2 * (Fintype.card J : ℝ) ≤ ∑ j, cutWeight x (A j) := by
    calc _ = ∑ _j : J, (2 : ℝ) := by simp; ring
         _ ≤ _ := sum_le_sum fun j _ ↦ hx.subtour (A j) (hne j) (hproper j)
  linarith only [hcuts,subtour_group_upper hx A hd f hf hcross]

#print axioms subtour_group_upper
#print axioms subtour_group_cost
end
end HalfCuts
