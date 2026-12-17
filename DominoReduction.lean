import DominoPrice

/-!
# Reduction of two dominoes

A triple has three different labels in each of two partitions.
The three cell intersections at these vertices are disjoint and nonempty.
After a change of handle, the three cut prices cover the two partitions.
-/

namespace Domino
open Finset CutObjectives FractionalCuts
noncomputable section

variable {V J : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem three_labels {p : V → Fin 3} {u v w : V} (h : rainbow p u v w) :
    Function.Injective (fun i : Fin 3 => p (![u,v,w] i)) := by
  obtain ⟨hu,hv,hw⟩ := h
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hu,hv,hw,Ne.symm hu,Ne.symm hv,Ne.symm hw]

private def hit (A : Fin 3 → Finset V) (u : V) : ℕ :=
  ∑ i, if u ∈ A i then 1 else 0

omit [Fintype V] in
private theorem hit_bound (A : Fin 3 → Finset V) (u : V)
    (hd : ∀ i j, u ∈ A i → u ∈ A j → i = j) :
    hit A u ≤ 1 := by
  by_cases h : ∃ i, u ∈ A i
  · obtain ⟨i,hi⟩ := h
    unfold hit
    rw [sum_eq_single i]
    · simp [hi]
    · intro j _ hn
      simp [show u ∉ A j from fun hj => hn (hd j i hj hi)]
    · simp
  push_neg at h
  simp [hit,h]

omit [Fintype V] in
private theorem two_charges (A : Fin 3 → Finset V)
    (p q : V → Fin 3) (u v : V)
    (hd : ∀ i j a b, a ∈ A i → b ∈ A j → p a = p b ∨ q a = q b → i = j)
    (he : ∀ i a b, p a = p b → q a = q b → a ∈ A i → b ∈ A i)
    (hsame : ∀ i a b, a ∈ A i → b ∈ A i → p a = p b ∧ q a = q b) :
    ∃ m : ℕ, (∑ i, delta (A i) u v) ≤ m ∧ m ≤ step p u v + step q u v ∧
      (hit A u + hit A v) % 2 = m % 2 := by
  by_cases h : p u = p v ∧ q u = q v
  · have hmem (i) : u ∈ A i ↔ v ∈ A i :=
      ⟨he i u v h.1 h.2,he i v u h.1.symm h.2.symm⟩
    refine ⟨0,?_,Nat.zero_le _,?_⟩
    · simp [delta,hmem]
    · have : hit A u = hit A v := by simp [hit,hmem]
      omega
  refine ⟨hit A u + hit A v,?_,?_,rfl⟩
  · unfold hit
    rw [← sum_add_distrib,Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hu : u ∈ A i <;> by_cases hv : v ∈ A i <;> simp [delta,hu,hv]
  have hu := hit_bound A u (fun i j hi hj => hd i j u u hi hj (Or.inl rfl))
  have hv := hit_bound A v (fun i j hi hj => hd i j v v hi hj (Or.inl rfl))
  by_cases ht : p u = p v ∨ q u = q v
  · have he' : hit A u = 0 ∨ hit A v = 0 := by
      by_cases ha : ∃ i, u ∈ A i
      · obtain ⟨i,hi⟩ := ha
        right
        have hb (j) : v ∉ A j := by
          intro hj
          obtain rfl := hd i j u v hi hj ht
          exact h (hsame _ _ _ hi hj)
        simp [hit,hb]
      push_neg at ha
      left
      simp [hit,ha]
    unfold step
    split_ifs <;> first | contradiction | omega
  push_neg at ht
  simp only [step,if_neg ht.1,if_neg ht.2]
  omega

theorem remove_pair {x : V → V → ℝ} (hx : SubtourFeasible x)
    (s : Finset J) (P : J → V → Fin 3) (H : V → ℕ) (i j : J)
    (t : Finset J) (hc : ∀ a b, count s P a b =
      step (P i) a b + step (P j) a b + count t P a b)
    {u v w : V} (hi : rainbow (P i) u v w) (hj : rainbow (P j) u v w) :
    ∃ K : V → ℕ, objective (price t P K) x + 6 ≤ objective (price s P H) x := by
  let f : Fin 3 → V := ![u,v,w]
  let A (k : Fin 3) := univ.filter fun z => P i z = P i (f k) ∧ P j z = P j (f k)
  have mem (z k) : z ∈ A k ↔ P i z = P i (f k) ∧ P j z = P j (f k) := by simp [A]
  have hd (k l : Fin 3) (a b) (ha : a ∈ A k) (hb : b ∈ A l)
      (he : P i a = P i b ∨ P j a = P j b) : k = l := by
    rw [mem] at ha hb
    rcases he with he|he
    · exact three_labels hi (ha.1.symm.trans (he.trans hb.1))
    · exact three_labels hj (ha.2.symm.trans (he.trans hb.2))
  have hs (k : Fin 3) : 2 ≤ cutWeight x (A k) := by
    have hmem (l) : f l ∈ A l := (mem _ _).mpr ⟨rfl,rfl⟩
    apply hx.subtour _ ⟨f k,hmem k⟩
    intro hall
    obtain ⟨l,hl⟩ := exists_ne k
    exact hl (hd l k (f l) (f l) (hmem l) (hall.symm ▸ mem_univ _) (Or.inl rfl))
  let K (z : V) := H z + hit A z
  have hpoint (a b) : price t P K a b + ∑ k, delta (A k) a b ≤ price s P H a b := by
    obtain ⟨m,hm,hle,hpar⟩ := two_charges A (P i) (P j) a b hd
      (by
        intro k y z h1 h2
        rw [mem,mem,h1,h2]
        exact id)
      (by
        intro k y z hy hz
        rw [mem] at hy hz
        exact ⟨hy.1.trans hz.1.symm,hy.2.trans hz.2.symm⟩)
    apply le_trans (add_le_add_left hm _)
    unfold price extra K
    rw [hc]
    norm_cast
    omega
  have hl : objective (fun a b => price t P K a b + ∑ k, delta (A k) a b) x ≤
      objective (price s P H) x :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (hpoint a b) (hx.nonneg a b)) (by norm_num)
  rw [objective_add,objective_sum] at hl
  simp only [objective_delta hx.symm] at hl
  have h6 : 6 ≤ ∑ k, cutWeight x (A k) := by
    have hh := sum_le_sum (s := univ) (fun k _ => hs k)
    norm_num at hh
    exact hh
  exact ⟨K,by linarith⟩

#print axioms remove_pair
end
end Domino
