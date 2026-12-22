import Graft.Frame

/-!
# Contact counts on the two sides of a tight cut

Tight arm suffixes determine the later contacts and the two side crossings.
-/

namespace Graft.Layout

open Finset
open scoped Classical
noncomputable section

variable {I E : Type} [Fintype I] [LinearOrder I] [Fintype E]
  (D : Layout I E)

/-- The number of contact edges in the cut of a set of blocks. -/
def width (S : Finset I) : ℕ :=
  (univ.filter fun e =>
    decide ((D.a e).1 ∈ S) ≠ decide ((D.b e).1 ∈ S)).card

private def between (A B : Finset I) : Finset E :=
  univ.filter fun e =>
    ((D.a e).1 ∈ A ∧ (D.b e).1 ∈ B) ∨
      ((D.a e).1 ∈ B ∧ (D.b e).1 ∈ A)

omit [Fintype I] in
private lemma width_union {A B : Finset I} (hAB : Disjoint A B) :
    D.width A + D.width B = D.width (A ∪ B) + 2 * (D.between A B).card := by
  unfold width between
  rw [card_filter, card_filter, card_filter, card_filter]
  rw [← sum_add_distrib, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have haa : ¬((D.a e).1 ∈ A ∧ (D.a e).1 ∈ B) := by
    exact fun h => Finset.disjoint_left.mp hAB h.1 h.2
  have hbb : ¬((D.b e).1 ∈ A ∧ (D.b e).1 ∈ B) := by
    exact fun h => Finset.disjoint_left.mp hAB h.1 h.2
  by_cases haA : (D.a e).1 ∈ A <;>
    by_cases haB : (D.a e).1 ∈ B <;>
    by_cases hbA : (D.b e).1 ∈ A <;>
    by_cases hbB : (D.b e).1 ∈ B <;>
    simp_all

omit [Fintype I] in
private lemma width_singleton {q : ℕ}
    (hp : ∀ p, (univ.filter (D.port p)).card = q) (i : I) :
    D.width {i} = 2 * q := by
  have he : D.width {i} = (univ.filter (D.inc i)).card := by
    unfold width
    congr 1
    ext e
    have hn := (D.lt e).ne
    by_cases ha : (D.a e).1 = i <;> by_cases hb : (D.b e).1 = i <;>
      simp_all [inc]
  rw [he,port_count,hp,hp,two_mul]

private def suffix (i : I) : Finset I :=
  univ.filter fun j => D.same i j ∧ i ≤ j

private def laterSet (i : I) : Finset I :=
  univ.filter fun j => D.same i j ∧ i < j

private def group (s t : Bool) : Finset I :=
  univ.filter fun i => D.side i = s ∧ D.arm i = t

private def sideSet (s : Bool) : Finset I :=
  univ.filter fun i => D.side i = s

private def boundarySet (S : Finset I) : Finset E :=
  univ.filter fun e =>
    decide ((D.a e).1 ∈ S) ≠ decide ((D.b e).1 ∈ S)

private lemma group_width {q : ℕ}
    (ht : ∀ i, D.width (D.suffix i) = 2 * q) (s t : Bool) :
    D.width (D.group s t) = 2 * q := by
  obtain ⟨i, his, hit⟩ := D.full s t
  have hG : (D.group s t).Nonempty := by
    exact ⟨i, by simp [group, his, hit]⟩
  let k := (D.group s t).min' hG
  have hk : k ∈ D.group s t := Finset.min'_mem _ _
  have hk' : D.side k = s ∧ D.arm k = t := by
    simpa [group] using hk
  have heq : D.suffix k = D.group s t := by
    ext j
    simp only [suffix, group, mem_filter, mem_univ, true_and]
    constructor
    · intro hj
      exact ⟨hj.1.1.symm.trans hk'.1, hj.1.2.symm.trans hk'.2⟩
    · intro hj
      have hjmem : j ∈ D.group s t := by simpa [group] using hj
      exact ⟨⟨hk'.1.trans hj.1.symm, hk'.2.trans hj.2.symm⟩,
        Finset.min'_le _ _ hjmem⟩
  rw [← heq, ht k]

omit [Fintype E] in
private lemma groups_disjoint (s : Bool) :
    Disjoint (D.group s false) (D.group s true) := by
  rw [Finset.disjoint_left]
  intro i hi0 hi1
  simp [group] at hi0 hi1
  exact Bool.false_ne_true (hi0.2.symm.trans hi1.2)

omit [Fintype E] in
private lemma groups_union (s : Bool) :
    D.group s false ∪ D.group s true = D.sideSet s := by
  ext i
  cases hs : D.side i <;> cases ht : D.arm i <;> cases s <;>
    simp [group, sideSet, hs, ht]

private lemma boundary_group (s t : Bool) :
    D.boundarySet (D.group s t) =
      D.between (D.group s false) (D.group s true) ∪
        univ.filter (D.across s t) := by
  ext e
  cases hsa : D.side (D.a e).1 <;>
    cases hta : D.arm (D.a e).1 <;>
    cases hsb : D.side (D.b e).1 <;>
    cases htb : D.arm (D.b e).1 <;>
    cases s <;> cases t <;>
    simp [boundarySet, group, between, across, hsa, hta, hsb, htb]

private lemma boundary_group_disjoint (s t : Bool) :
    Disjoint (D.between (D.group s false) (D.group s true))
      (univ.filter (D.across s t)) := by
  rw [Finset.disjoint_left]
  intro e heb hea
  have hea := (mem_filter.mp hea).2
  simp only [between, mem_filter, mem_univ, true_and, group] at heb
  rcases heb with ⟨ha, hb⟩ | ⟨ha, hb⟩
  all_goals
    rcases hea with hea | hea
    · exact hea.2.2 hb.1
    · exact hea.2.2 ha.1

private lemma later_count {q : ℕ}
    (ht : ∀ i, D.width (D.suffix i) = 2 * q)
    (hp : ∀ p, (univ.filter (D.port p)).card = q)
    (i : I) (hi : ¬ D.last i) :
    (univ.filter (D.out i)).card = q := by
  have hR : (D.laterSet i).Nonempty := by
    obtain ⟨j, hj, hij⟩ : ∃ j, D.same i j ∧ i < j :=
      Classical.not_not.mp hi
    exact ⟨j, by simp [laterSet, hj, hij]⟩
  let k := (D.laterSet i).min' hR
  have hk : k ∈ D.laterSet i := by
    exact Finset.min'_mem _ _
  have hk' : D.same i k ∧ i < k := by
    simpa [laterSet] using hk
  have hRk : D.laterSet i = D.suffix k := by
    ext j
    simp only [laterSet, suffix, mem_filter, mem_univ, true_and]
    constructor
    · intro hj
      have hjmem : j ∈ D.laterSet i := by
        simpa [laterSet] using hj
      have hkj : k ≤ j := Finset.min'_le _ _ hjmem
      exact ⟨⟨hk'.1.1.symm.trans hj.1.1,
        hk'.1.2.symm.trans hj.1.2⟩, hkj⟩
    · intro hj
      exact ⟨⟨hk'.1.1.trans hj.1.1, hk'.1.2.trans hj.1.2⟩,
        lt_of_lt_of_le hk'.2 hj.2⟩
  have hSi : D.suffix i = {i} ∪ D.laterSet i := by
    ext j
    simp only [suffix, laterSet, mem_filter, mem_univ, true_and,
      mem_union, mem_singleton]
    constructor
    · intro hj
      rcases eq_or_lt_of_le hj.2 with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨hj.1, h⟩
    · intro hj
      rcases hj with h | h
      · subst j
        exact ⟨⟨rfl, rfl⟩, le_rfl⟩
      · exact ⟨h.1, h.2.le⟩
  have hd : Disjoint ({i} : Finset I) (D.laterSet i) := by
    rw [Finset.disjoint_left]
    intro j hj hjR
    have hji : j = i := by simpa using hj
    subst j
    simp [laterSet] at hjR
  have hb : D.between {i} (D.laterSet i) = univ.filter (D.out i) := by
    ext e
    simp only [between, mem_filter, mem_univ, true_and, mem_singleton,
      laterSet]
    constructor
    · intro h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨ha, hb.1⟩
      · exfalso
        have hab : (D.a e).1 < i := by
          simpa [hb] using D.lt e
        exact (lt_asymm ha.2 hab)
    · intro h
      have hab : i < (D.b e).1 := by
        simpa [h.1] using D.lt e
      exact Or.inl ⟨h.1, h.2, hab⟩
  have hw := D.width_union hd
  rw [← hSi, ht i, D.width_singleton hp i, hb, hRk, ht k] at hw
  omega

private lemma cross_count {q : ℕ}
    (ht : ∀ i, D.width (D.suffix i) = 2 * q)
    (hs : ∀ s, D.width (D.sideSet s) = 2 * q) (s t : Bool) :
    (univ.filter (D.across s t)).card = q := by
  have hw := D.width_union (D.groups_disjoint s)
  rw [D.groups_union s, hs s, D.group_width ht s false,
    D.group_width ht s true] at hw
  have hbetween :
      (D.between (D.group s false) (D.group s true)).card = q := by
    omega
  have hparts := card_union_of_disjoint (D.boundary_group_disjoint s t)
  rw [← D.boundary_group s t] at hparts
  have hboundary : (D.boundarySet (D.group s t)).card = 2 * q := by
    simpa [boundarySet, width] using D.group_width ht s t
  rw [hboundary, hbetween] at hparts
  omega

/-- Tight arm suffixes and tight sides give all the contact counts. -/
theorem counts {q : ℕ}
    (hp : ∀ p, (univ.filter (D.port p)).card = q)
    (ht : ∀ i, D.width
      (univ.filter fun j =>
        D.side i = D.side j ∧ D.arm i = D.arm j ∧ i ≤ j) = 2 * q)
    (hs : ∀ s, D.width (univ.filter fun j => D.side j = s) = 2 * q) :
    D.Counts q := by
  have ht' : ∀ i, D.width (D.suffix i) = 2 * q := by
    intro i
    simpa [suffix, same, and_assoc] using ht i
  have hs' : ∀ s, D.width (D.sideSet s) = 2 * q := by
    intro s
    simpa [sideSet] using hs s
  exact ⟨hp, D.later_count ht' hp, D.cross_count ht' hs'⟩

end
end Graft.Layout
