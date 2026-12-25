import RailWalkCover

/-!
# A strict two-fifths bound for at most six rows

At each triangle a row has one or three hits. Two disjoint rows give
three matchings. Otherwise each pair of rows has mass below two fifths.
This forces six rows and two hits per edge in the list.
-/

namespace RailBridge.Subdivision

open Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype J] in
private theorem pair_mass (w : J → ℝ) (h : ∀ j k, j ≠ k → w j + w k < 2/5)
    (S : Finset J) (hS : 2 ≤ S.card) : ∑ j ∈ S, w j < S.card / 5 := by
  have hn : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,hm⟩ := S.exists_max_image w hn
  by_cases hw : w a < 1/5
  · have hlt := sum_lt_sum_of_nonempty hn fun j hj => (hm j hj).trans_lt hw
    rw [sum_const,nsmul_eq_mul] at hlt
    linarith
  have he := card_erase_of_mem ha
  have hp : (S.erase a).Nonempty := card_pos.mp (by omega)
  have ht := sum_lt_sum_of_nonempty hp fun j hj => h j a (ne_of_mem_erase hj)
  have hc : ((S.erase a).card : ℝ) + 1 = S.card := by exact_mod_cast (show
      (S.erase a).card + 1 = S.card by omega)
  have he' : (1 : ℝ) ≤ (S.erase a).card := by exact_mod_cast hp.card_pos
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at ht
  nlinarith [sum_erase_add S w ha]

private theorem disjoint_odd_cover (R : Equiv.Perm (I × Bool)) {A B : Finset I}
    (ha : ∀ p, Odd (Hits R A p)) (hb : ∀ p, Odd (Hits R B p))
    (hd : Disjoint A B) : Cover R 1 := by
  let C := (A ∪ B)ᶜ
  let D : Fin 3 → Finset I := ![A,B,C]
  apply cover_of_hits D
  · intro i
    have h : i ∈ A → i ∉ B := fun hA => disjoint_left.mp hd hA
    change (univ.filter fun j : Fin 3 => i ∈ D j).card ≤ 1
    rw [card_filter,Fin.sum_univ_three]
    by_cases hA : i ∈ A
    · simp [Fin.sum_univ_succ,D,C,hA,h hA]
    by_cases hB : i ∈ B <;> simp [Fin.sum_univ_succ,D,C,hA,hB]
  · intro j p
    obtain ⟨u,hu⟩ := ha p
    obtain ⟨v,hv⟩ := hb p
    have hi (i : I) : (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0) +
        (if i ∈ C then 1 else 0) = 1 := by
      have h : i ∈ A → i ∉ B := fun hA => disjoint_left.mp hd hA
      by_cases hA : i ∈ A
      · simp [C,hA,h hA]
      by_cases hB : i ∈ B <;> simp [C,hA,hB]
    have hs : Hits R A p + Hits R B p + Hits R C p = 3 := by
      unfold Hits
      have := hi p.1
      have := hi (R p).1
      have := hi (R (R p)).1
      omega
    fin_cases j <;> simp [D] <;> omega

/-- Odd hits suffice. With no disjoint rows, six rows give a double cover. -/
theorem matching_rigidity (R : Equiv.Perm (I × Bool)) (D : J → Finset I)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hwsum : ∑ j, w j = 1)
    (hodd : ∀ j p, Odd (Hits R (D j) p)) (hcard : Fintype.card J ≤ 6)
    (hcap : ∀ i, (∑ j, w j * if i ∈ D j then 1 else 0) < (2 : ℝ) / 5) :
    Cover R 1 ∨ Fintype.card J = 6 ∧ Cover R 2 := by
  by_cases h : ∃ j k, Disjoint (D j) (D k)
  · obtain ⟨j,k,hd⟩ := h
    exact .inl (disjoint_odd_cover R (hodd j) (hodd k) hd)
  have common (j k) := not_disjoint_iff.mp (show ¬Disjoint (D j) (D k) from
    fun hd => h ⟨j,k,hd⟩)
  have small (i) (S : Finset J) (hs : ∀ j ∈ S, i ∈ D j) : ∑ j ∈ S, w j < 2/5 := by
    apply lt_of_le_of_lt _ (hcap i)
    simp only [mul_ite,mul_one,mul_zero,← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_filter.mpr ⟨mem_univ _,hs j hj⟩) (fun j _ _ => hw j)
  have pair (j k) (hne : j ≠ k) : w j + w k < 2/5 := by
    obtain ⟨i,hi,hi'⟩ := common j k
    simpa [hne] using small i {j,k} (by simp [hi,hi'])
  have hj : Fintype.card J = 6 := by
    by_cases hh : 2 ≤ Fintype.card J
    · have ht := pair_mass w pair univ (by simpa using hh)
      rw [card_univ,hwsum] at ht
      have h5 : 5 < Fintype.card J := by exact_mod_cast
          (show (5 : ℝ) < Fintype.card J by linarith)
      omega
    have htop : ∀ j, w j ≤ 2/5 := by
      intro j
      obtain ⟨i,hi,_⟩ := common j j
      exact le_of_lt (by simpa using small i {j} (by simp [hi]))
    have ht := sum_le_sum (s := univ) fun j _ => htop j
    rw [sum_const,nsmul_eq_mul,card_univ,hwsum] at ht
    have h1 : (Fintype.card J : ℝ) ≤ 1 := by exact_mod_cast (show Fintype.card J ≤ 1 by omega)
    linarith
  refine .inr ⟨hj,?_⟩
  let e : Fin (3*2) ≃ J := Fintype.equivOfCardEq (by simp [hj])
  apply cover_of_hits (fun j => D (e j))
  · intro i
    let A := univ.filter fun j => i ∈ D j
    have hc : (univ.filter fun j => i ∈ D (e j)).card = A.card := by
      rw [card_filter,Equiv.sum_comp e (fun j => if i ∈ D j then 1 else 0)]
      exact (card_filter _ _).symm
    rw [hc]
    by_contra! hn
    obtain ⟨S,_,hs,he⟩ := exists_subsuperset_card_eq (empty_subset A) (by simp)
      (show 3 ≤ A.card by omega)
    have ht := small i S fun j hj => (mem_filter.mp (hs hj)).2
    have hsc : Sᶜ.card = 3 := by rw [card_compl,hj,he]
    have hu := pair_mass w pair Sᶜ (by omega)
    rw [hsc] at hu
    have := sum_add_sum_compl S w
    rw [hwsum] at this
    norm_num at hu
    linarith
  · intro j p
    obtain ⟨t,ht⟩ := hodd (e j) p
    omega

omit [Fintype I] in
/-- A three-matching cover gives a double cover by repetition. -/
theorem Cover.twice {R : Equiv.Perm (I × Bool)} (h : Cover R 1) : Cover R 2 := by
  obtain ⟨D,hm,hc⟩ := h
  let e : Fin (3*2) ≃ Fin (3*1) × Bool := Fintype.equivOfCardEq (by simp)
  refine ⟨fun j => D (e j).1,fun j => hm _,fun i => ?_⟩
  rw [card_filter,Equiv.sum_comp e (fun a => if i ∈ D a.1 then 1 else 0),Fintype.sum_prod_type]
  change (∑ j : Fin (3*1), ∑ _ : Bool, if i ∈ D j then 1 else 0) = 2
  rw [sum_comm]
  simp [← card_filter,hc]

#print axioms matching_rigidity
#print axioms Cover.twice

end RailBridge.Subdivision
