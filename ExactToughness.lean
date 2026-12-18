import PriceGain

/-!
# Toughness of the support on edges without a rounding error

Use one cut for each part. Each vertex in no part has a potential of one.
A price can increase only on an edge between two different parts.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ} {k : ℕ} {M : Multiset (Finset V)}

/-- Each component of the graph of unrounded edges needs a different separator vertex. -/
theorem exact_support_bound (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) (hk : 0 < k)
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ) (he : ∀ a b, Even (lengthSum M a b))
    (hbad : objective (treePrice M k) x < ((M.card ⌈/⌉ k : ℕ) : ℝ))
    (hmin : ∀ L : Multiset (Finset V), (∀ S ∈ L, S.Nonempty ∧ S ≠ univ) →
      (∀ a b, Even (lengthSum L a b)) →
      objective (treePrice L k) x < ((L.card ⌈/⌉ k : ℕ) : ℝ) →
      k * (M.card ⌈/⌉ k) - M.card ≤ k * (L.card ⌈/⌉ k) - L.card)
    {J : Type} [Fintype J] (hJ : 2 ≤ Fintype.card J) (A : J → Finset V)
    (hne : ∀ i, (A i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hz : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, k ∣ halfDist M a b → x a b = 0) :
    Fintype.card J + ∑ i, (A i).card ≤ Fintype.card V := by
  classical
  letI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hJ
  let P := (univ : Finset J).val.map A
  let p (v : V) := if ∃ i, v ∈ A i then 0 else 1
  have hp (S) (hS : S ∈ P) : S.Nonempty ∧ S ≠ univ := by
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hS
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨b,hb⟩ := hne j
    exact ⟨hne _,fun h => disjoint_left.mp (hd j i hj) hb (h.symm ▸ mem_univ b)⟩
  have hdep (a : V) : depth P a = ∑ i, if a ∈ A i then 1 else 0 := by
    simp [depth,P,Multiset.map_map,Function.comp_def]
  have hit (a : V) : depth P a + p a = 1 := by
    rw [hdep]
    by_cases ha : ∃ i, a ∈ A i
    · rw [show p a = 0 by simp [p,ha]]
      obtain ⟨i,hi⟩ := ha
      rw [sum_eq_single i]
      · simp [hi]
      · intro j _ hj
        simp [disjoint_left.mp (hd i j hj.symm) hi]
      · simp
    · push_neg at ha
      simp [p,ha]
  have hlen (a b : V) :
      lengthSum P a b + 2 * (P.toList.map fun S => inside S a b).sum =
        depth P a + depth P b := by
    simpa using length_depth P.toList a b
  have hpar (a b : V) : Even (lengthSum P a b + p a + p b) := by
    rw [Nat.even_iff]
    have := hit a
    have := hit b
    have := hlen a b
    omega
  have hal (a b : V) (_ : x a b ≠ 0) : lengthSum P a b ≤ p a + p b + 2 := by
    have := hit a
    have := hit b
    have := hlen a b
    omega
  have hex (a b : V) (hab : x a b ≠ 0) (heq : k ∣ halfDist M a b) :
      lengthSum P a b ≤ p a + p b := by
    by_cases hzero : p a + p b = 0
    · have he' (S) (hS : S ∈ P) : across S a b = 0 := by
        obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hS
        have hh := Nat.add_eq_zero_iff.mp hzero
        simp [p] at hh
        obtain ⟨⟨j,hj⟩,⟨l,hl⟩⟩ := hh
        have : j = l := Classical.byContradiction fun h => hab (hz j l h a hj b hl heq)
        subst l
        by_cases h : i = j
        · simp [across,h,hj,hl]
        simp [across,disjoint_left.mp (hd j i (Ne.symm h)) hj,disjoint_left.mp (hd j i (Ne.symm h)) hl]
      suffices lengthSum P a b = 0 by omega
      apply Multiset.sum_eq_zero
      intro z hz'
      obtain ⟨S,hS,rfl⟩ := Multiset.mem_map.mp hz'
      exact he' S hS
    have := hit a
    have := hit b
    have := hlen a b
    omega
  have hcard := split_gain_bound hx hn hk hm he hbad hmin P hp p hpar hal hex
  have ht := sum_congr (s₁ := univ) rfl (fun a _ => hit a)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_univ] at ht
  have heq : ∑ v, depth P v = ∑ i, (A i).card := by
    simp_rw [hdep]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by simp [← card_filter]
  rw [heq] at ht
  simp [P] at hcard
  omega

#print axioms exact_support_bound
end
end HalfCuts
