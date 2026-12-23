import Prescribed.Walks
import Prescribed.Chain
import Prescribed.Free

/-!
# Arbitrary contact pairs in one quartic atom

Delete the root. Prescribe any two different neighbors as the odd vertices.
The same list works for all edge prices. At each other vertex, the mean charge
for the three boundary sizes zero, two and four is at most one.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {M : V → Finset E} {A : Finset V}
variable {D : Finset E} {L : Finset (SearchGroup V E)} {c : SearchGroup V E}
    {v : V} {q : ℕ} {X : Fin (3*q) → Finset E}


theorem terminal_search (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hx : Touch g r x) (hy : Touch g r y) (hxy : x ≠ y) :
    ∃ L, SearchGroups g y (((univ.erase r).erase x).erase y) L ∧
      (∀ c ∈ L, c.center = y → c.edges = star g y \ (star g r ∪ star g x)) ∧
      ∀ Q K P, GateCut g r Q K P → y ∈ Q → x ∈ P →
      ∃ v ∈ K, ∀ c ∈ L, c.center = v → c.edges.card ≤ 1 := by
  by_cases ho : ∃ Q K P, GateCut g r Q K P ∧ y ∈ Q ∧ x ∈ P
  · obtain ⟨l,hd,hc,hh,hm,hroute⟩ := global_gate_route hg hl h6 hn hx hy hxy ho
    refine search_route hg hl h6 hn hx hy hxy l hd hc hh hm ?_ hroute
    obtain ⟨Q,K,P,H,h₁,h₂⟩ := ho
    obtain ⟨a,w,_,d,t,e,he,_⟩ := hroute Q K P H h₁ h₂
    intro h
    have := congrArg List.length (he.symm.trans h)
    simp at this
    omega
  exact search_no_separator hg hl h6 hn hx hy hxy ho

#print axioms terminal_search

/-- For each pair of contacts, obtain a finite list with the prescribed ends in each row.
Each row uses X once. It uses two copies of each absent edge in S. -/
theorem prescribed_walks (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hx : Touch g r x) (hy : Touch g r y) (hxy : x ≠ y) :
    ∃ S D : Finset E, Disjoint S D ∧ Disjoint (S ∪ D) (star g r) ∧
      star g x \ star g r ⊆ D ∧ D.card = 2 * S.card + 1 ∧ D.card < Fintype.card V ∧
      ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
        (∀ i, Disjoint (X i) (star g r)) ∧
        (∀ i, ∀ z : V → ZMod 2, (∑ e ∈ X i, (z (g e).1 + z (g e).2)) = z x + z y) ∧
        (∀ i, Joins g (X i ∪ (S \ X i)) (univ.erase r)) ∧
        (∀ w : E → ℝ, (∑ i, ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ S \ X i, w e)) =
          (q : ℝ) * (2 * (∑ e ∈ univ \ star g r, w e) +
            2 * (∑ e ∈ S, w e) - ∑ e ∈ D, w e)) ∧
        ∀ v ≠ r, (∑ i,
          let k := (X i ∩ star g v).card + if v = x ∨ v = y then 1 else 0
          if k = 2 then (0 : ℕ) else if k = 4 then 2 else 3) ≤ 3 * q := by
  obtain ⟨L,h,hf,hc⟩ := terminal_search hg hl h6 hn hx hy hxy
  have hz : y ∈ (univ.erase r).erase x := by simp [hy.1.symm,hxy.symm]
  exact h.prescribed_walks hg hl h6 hn (insert_erase hz) hx hy hxy hf (not_mem_erase _ _) hc

#print axioms prescribed_walks


/-- When the internal prices lie in one interval, any prescribed pair admits this cost. -/
theorem prescribed_price (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hx : Touch g r x) (hy : Touch g r y) (hxy : x ≠ y)
    (w : E → ℝ) {a d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ e ∉ star g r, a ≤ w e ∧ w e ≤ a + d) :
    ∃ X F : Finset E, Disjoint (X ∪ F) (star g r) ∧
      (∀ z : V → ZMod 2, (∑ e ∈ X, (z (g e).1 + z (g e).2)) = z x + z y) ∧
      Joins g (X ∪ F) (univ.erase r) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) ≤
        2 * (∑ e ∈ univ \ star g r, w e) + ((Fintype.card V : ℝ) - 2) * d - a := by
  obtain ⟨S,D,_,hdis,_,hcount,hlt,q,hq,X,hr,he,hj,hp,_⟩ :=
    prescribed_walks hg hl h6 hn hx hy hxy
  obtain ⟨hs,hD⟩ := disjoint_union_left.mp hdis
  have h₁ : (∑ e ∈ S, w e) ≤ ∑ _ ∈ S, (a + d) :=
    sum_le_sum fun e h => (hw e (disjoint_left.mp hs h)).2
  have h₂ : (∑ _ ∈ D, a) ≤ ∑ e ∈ D, w e :=
    sum_le_sum fun e h => (hw e (disjoint_left.mp hD h)).1
  rw [sum_const,nsmul_eq_mul] at h₁
  rw [sum_const,nsmul_eq_mul,hcount] at h₂
  push_cast at h₂
  have hc : 2 * (S.card : ℝ) + 2 ≤ Fintype.card V := by
    exact_mod_cast show 2 * S.card + 2 ≤ Fintype.card V by omega
  let p (i) := (∑ e ∈ X i, w e) + 2 * ∑ e ∈ S \ X i, w e
  let B := 2 * (∑ e ∈ univ \ star g r, w e) + ((Fintype.card V : ℝ) - 2) * d - a
  have havg : (∑ i, 3 * p i) ≤ ∑ _ : Fin (3*q), B := by
    rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold p B
    rw [hp w]
    push_cast
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hc hd]
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le
    (card_pos.mp (by rw [card_univ,Fintype.card_fin]; omega)) havg
  exact ⟨X i,S \ X i,disjoint_union_left.mpr ⟨hr i,hs.mono_left sdiff_subset⟩,
    he i,hj i,hi⟩

#print axioms prescribed_price


/-- For n vertices before deletion, at most (4 n − 9)/3 edges suffice inside the shore. -/
theorem prescribed_length (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hx : Touch g r x) (hy : Touch g r y) (hxy : x ≠ y) :
    ∃ X F : Finset E, Disjoint (X ∪ F) (star g r) ∧
      (∀ z : V → ZMod 2, (∑ e ∈ X, (z (g e).1 + z (g e).2)) = z x + z y) ∧
      Joins g (X ∪ F) (univ.erase r) ∧
      3 * (X.card + 2 * F.card) + 9 ≤ 4 * Fintype.card V := by
  obtain ⟨X,F,hr,hp,hj,hc⟩ := prescribed_price hg hl h6 hn hx hy hxy
    (fun _ => 1) (a := 1) (d := 0) le_rfl (by simp)
  refine ⟨X,F,hr,hp,hj,?_⟩
  simp only [sum_const,nsmul_eq_mul,mul_one,mul_zero,add_zero] at hc
  have h := card_sdiff_add_card_eq_card (subset_univ (star g r))
  rw [hg.degree,card_univ,Turns.four_count hg hl] at h
  have h' : (((univ \ star g r).card : ℝ) + 4) = 2 * Fintype.card V := by
    exact_mod_cast h
  exact_mod_cast show 3 * ((X.card : ℝ) + 2 * F.card) + 9 ≤ 4 * Fintype.card V by
    linarith only [h',hc]

#print axioms prescribed_length

end
end RailBridge.Paired
