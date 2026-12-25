import SimpleSplit

/-!
# Direct and shortcut counts from an even subset

Duplicate some omitted cap edges. Each duplicate has an unmarked head.
It uses both edges into the head tip. The balance equation then determines
which single uses need a shortcut.
-/

namespace RailBridge.Subdivision.Triangles

open Finset LineCore

variable {I : Type} {R : Equiv.Perm (I × Bool)} {k : ℕ}

/-- An unmarked path has value one at `u`. Both ports of a marked path
have even incidence. The two edge types are the direct edge `x` and the
shortcut `y`. -/
structure CapRow (R : Equiv.Perm (I × Bool)) where
  u : I → ℕ
  x : I × Bool → ℕ
  y : I × Bool → ℕ
  unit : ∀ i, u i ≤ 1
  direct : ∀ p, x p ≤ 1
  short : ∀ p, y p ≤ 1
  balance : ∀ p, x p + (x (R.symm p) + y (R.symm p)) = u p.1 + y p

/-- The single uses suffice for connectivity when all shortcuts follow one direction. -/
def CapRow.connected (d : CapRow R) : Prop :=
  ∀ g : I → Bool, (∀ p, d.x p + d.y p = 1 → g p.1 = g (R p).1) → ∀ i j, g i = g j

/-- At a path of length two both exchanges need both end steps.
A duplicate on this side can block the only available exchange. -/
def CapRow.exposed (d : CapRow R) (i : I) (s : Bool) : Prop :=
  d.u i = 1 ∧ d.x (i,s) + d.y (i,s) ≠ 1 ∧ d.x (i,!s) + d.y (i,!s) = 1

instance (d : CapRow R) (i : I) (s : Bool) : Decidable (d.exposed i s) := by
  unfold CapRow.exposed
  infer_instance

/-- Select outside the second set first. -/
theorem select_outside {J : Type} [DecidableEq J] {S : Finset J} (T : Finset J)
    {n : ℕ} (hn : n ≤ S.card) :
    ∃ D ⊆ S, D.card = n ∧ ((D ∩ T).card = 0 ∨ (D ∩ T).card + (S \ T).card ≤ n) := by
  by_cases h : n ≤ (S \ T).card
  · obtain ⟨D,hD,hc⟩ := exists_subset_card_eq h
    refine ⟨D,hD.trans sdiff_subset,hc,.inl (card_eq_zero.mpr (eq_empty_of_forall_not_mem ?_))⟩
    intro j hj
    exact (mem_sdiff.mp (hD (mem_inter.mp hj).1)).2 (mem_inter.mp hj).2
  obtain ⟨D,hd,hD,hc⟩ := exists_subsuperset_card_eq (sdiff_subset (t := T)) (le_of_not_ge h) hn
  refine ⟨D,hD,hc,.inr ?_⟩
  have hs : S \ T ⊆ D \ T :=
    fun _ hj => mem_sdiff.mpr ⟨hd hj,(mem_sdiff.mp hj).2⟩
  have := card_le_card hs
  have := card_sdiff_add_card_inter D T
  omega

/-- If the count on an edge is even, the absent rows have enough space
for double uses at unmarked heads. At most half of any one prescribed
set of rows need a duplicate. -/
private theorem fill_count (f u : Fin (3*k) → ℕ) (T : Finset (Fin (3*k)))
    (hf : ∀ j, f j ≤ 1)
    (hu : ∀ j, u j ≤ 1)
    (hf' : ∑ j, f j ≤ 2*k) (hu' : 2*k ≤ ∑ j, u j) (he : Even (∑ j, f j)) :
    ∃ b : Fin (3*k) → ℕ, (∑ j, b j = 2*k) ∧
      2 * (T.filter fun j => b j = 2).card ≤ T.card ∧
      ∀ j, b j = f j ∨ (f j = 0 ∧ u j = 1 ∧ b j = 2) := by
  let S := univ.filter fun j => f j = 0 ∧ u j = 1
  have hcap : 2*k ≤ (∑ j, f j) + S.card := by
    apply hu'.trans
    rw [show S.card = _ from card_filter (s := univ) (p := fun j => f j = 0 ∧ u j = 1),
      ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have := hu j
    split <;> omega
  obtain ⟨m,hm⟩ := he
  obtain ⟨D,hD,hd,hout⟩ := select_outside T (show k - m ≤ S.card by omega)
  refine ⟨fun j => f j + if j ∈ D then 2 else 0,?_,?_,fun j => ?_⟩
  · rw [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,hd,smul_eq_mul]
    omega
  · have hsub : (T.filter fun j => f j + (if j ∈ D then 2 else 0) = 2) ⊆ D ∩ T := by
      intro j hj
      obtain ⟨ht,heq⟩ := mem_filter.mp hj
      have := hf j
      exact mem_inter.mpr ⟨by split at heq <;> first | assumption | omega,ht⟩
    refine (Nat.mul_le_mul_left 2 (card_le_card hsub)).trans ?_
    have := card_sdiff_add_card_inter S T
    have := card_le_card (inter_subset_right (s₁ := S) (s₂ := T))
    omega
  by_cases hj : j ∈ D
  · obtain ⟨hf,hu⟩ := (mem_filter.mp (hD hj)).2
    exact .inr ⟨hf,hu,by simp [hf,hj]⟩
  simp [hj]

theorem put_edges {f g u b d : ℕ} (hf : f ≤ 1) (hg : g ≤ 1)
    (h : u = (f+g) % 2) (hb : b = f ∨ (f = 0 ∧ b = 2))
    (hd : d = g ∨ (g = 0 ∧ u = 1 ∧ d = 2)) :
    ∃ x y : ℕ, x ≤ 1 ∧ y ≤ 1 ∧ x+y = b ∧ x+d = u+y ∧ (x+y = 1 ↔ f = 1) := by
  refine ⟨(b+u-d)/2,(b+d-u)/2,?_⟩
  omega

variable [Fintype I] [DecidableEq I]

/-- The surplus of unmarked rows at a path is even. For each extra pair
there is one extra direct edge and one fewer shortcut at each end. -/
theorem cap_rows {f : Fin (3*k) → I × Bool → ℕ} (hR : ∀ p, p.1 ≠ (R p).1)
    (h : SimpleSplit R f) (he : ∀ p, Even (∑ j, f j p)) :
    ∃ (d : Fin (3*k) → CapRow R) (t : I → ℕ),
      (∀ j, (d j).connected) ∧
      (∀ i, ∑ j, (d j).u i = 2*k + 2*t i) ∧
      (∀ p, ∑ j, (d j).x p = k + t p.1) ∧
      (∀ p, (∑ j, (d j).y p) + t p.1 = k) ∧
      (∀ i s, 2 * ((univ.filter fun j => (d j).exposed i s).filter
        fun j => (d j).x (i,s) + (d j).y (i,s) = 2).card ≤
          (univ.filter fun j => (d j).exposed i s).card) := by
  obtain ⟨hdeg,hquota,hc,hf,hb⟩ := h
  let u (j i) := (∑ e ∈ side R (i,false), f j e) % 2
  have hu (j i) : u j i ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
  have hq (i) : 2*k ≤ ∑ j, u j i := by
    refine (hquota i).trans ?_
    rw [card_filter]
    apply sum_le_sum
    intro j _
    unfold u
    split
    next h => exact (Nat.odd_iff.mp h).ge
    exact Nat.zero_le _
  have hside (j) (p : I × Bool) : u j p.1 = (f j p + f j (R.symm p)) % 2 := by
    obtain ⟨i,b⟩ := p
    unfold u
    rw [side_sum_symm hR]
    cases b
    · rfl
    obtain ⟨_,_,hdis,heq,_⟩ := LineCore.split hR i
    have hpar := hdeg j i
    rw [← heq,sum_union hdis,side_sum_symm hR,side_sum_symm hR,Nat.even_iff] at hpar
    dsimp only
    omega
  let T (p : I × Bool) := univ.filter fun j =>
    u j p.1 = 1 ∧ f j p ≠ 1 ∧ f j (p.1,!p.2) = 1
  choose b hsum hdup hfill using fun p => fill_count (fun j => f j p) (fun j => u j (R p).1)
    (T p) (fun j => hf j p) (fun j => hu j _) (hb p) (hq _) (he p)
  have hloc (j p) := put_edges (b := b p j) (d := b (R.symm p) j) (hf j p)
    (hf j (R.symm p)) (hside j p)
    ((hfill p j).imp_right fun h => ⟨h.1,h.2.2⟩)
    (by simpa using hfill (R.symm p) j)
  choose x y hx hy hxy hbal hone using hloc
  have hconn (j) (g : I → Bool) (hg : ∀ p, x j p + y j p = 1 → g p.1 = g (R p).1) :
      ∀ i l, g i = g l := by
    apply hc j g
    intro p hp
    exact hg p ((hone j p).mpr (le_antisymm (hf j p) (mem_filter.mp hp).2))
  let d (j) : CapRow R := ⟨u j,x j,y j,hu j,hx j,hy j,
    fun p => by rw [hxy]; exact hbal j p⟩
  have htot (p) : (∑ j, x j p) + (∑ j, y j p) = 2*k := by
    rw [← sum_add_distrib]
    simpa only [hxy] using hsum p
  have hbal' (p) : (∑ j, x j p) + 2*k = (∑ j, u j p.1) + ∑ j, y j p := by
    have ht := sum_congr (s₁ := univ) rfl fun j _ => hbal j p
    simpa only [sum_add_distrib,hsum] using ht
  let t (i) := k - ∑ j, y j (i,false)
  have ht (i) : ∑ j, u j i = 2*k + 2*t i := by
    have := htot (i,false)
    have hlow := hbal' (i,false)
    dsimp only at hlow
    have := hq i
    unfold t
    omega
  refine ⟨d,t,hconn,ht,fun p => ?_,fun p => ?_,fun i s => ?_⟩
  · simp only [d]
    have := ht p.1
    have := htot p
    have := hbal' p
    omega
  · simp only [d]
    have := ht p.1
    have := htot p
    have := hbal' p
    omega
  have hT : (univ.filter fun j => (d j).exposed i s) = T (i,s) := by
    simp only [CapRow.exposed,d,T,ne_eq,hone]
  rw [hT]
  simpa only [d,hxy] using hdup (i,s)

#print axioms cap_rows

end RailBridge.Subdivision.Triangles
