import KleinWalks

/-!
# A limit of three walks on chains of squares

Two consecutive ports with equal values in every two-bit flow
force an even total on their two outer sides in every row.
At least one row omits both sides. Four such pairs cannot occur
if every two pairs contain a cut between them.
-/

namespace RailBridge.CapWord.Klein
open Finset Binary Subdivision Subdivision.LineCore FractionalCuts RailMixture TSPRealTours

variable {E : Type} [Fintype E] [DecidableEq E] {R : Equiv.Perm (E × Bool)}
    {f : Fin 3 → E × Bool → ℕ}

omit [Fintype E] [DecidableEq E] in
theorem passage_even {z : E → Tint} {w : E × Bool → ℕ}
    (hp : ∀ p, (w p : ZMod 2) + w (R.symm p) = (z p.1).1)
    (p : E × Bool) (he : z p.1 = z (R p).1) :
    Even (w (R.symm p) + w (R p)) := by
  have ha := hp (R p)
  rw [Equiv.symm_apply_apply,add_comm,← he,← hp] at ha
  rw [← ZMod.eq_zero_iff_even,Nat.cast_add,add_left_cancel ha]
  exact (show ∀ a : ZMod 2, a + a = 0 by decide) _

omit [DecidableEq E] in
/-- In a connected row with even passages at all the pairs, the
total use is at least twice the number of pairs minus two. -/
theorem passage_cost {I : Type} [Fintype I] (a : I → E × Bool)
    (hcut : ∀ i j, i ≠ j → ∃ g : E → Bool, PathSubtour.Nonconstant g ∧
      ∀ p, g p.1 ≠ g (R p).1 →
        p = R.symm (a i) ∨ p = R (a i) ∨ p = R.symm (a j) ∨ p = R (a j))
    (w : E × Bool → ℕ)
    (hc : Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < w p))
    (he : ∀ i, Even (w (R.symm (a i)) + w (R (a i)))) :
    2 * Fintype.card I ≤ (∑ i, (w (R.symm (a i)) + w (R (a i)))) + 2 := by
  let x := fun i => w (R.symm (a i)) + w (R (a i))
  have hz : (univ.filter fun i => x i = 0).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    have h₁ : w (R.symm (a i)) + w (R (a i)) = 0 := (mem_filter.mp hi).2
    have h₂ : w (R.symm (a j)) + w (R (a j)) = 0 := (mem_filter.mp hj).2
    by_contra hn
    obtain ⟨g,⟨u,v,hu⟩,hg⟩ := hcut i j hn
    apply hu
    refine hc g ?_ u v
    intro p hp
    have h := (mem_filter.mp hp).2
    change g p.1 = g (R p).1
    by_contra hs
    rcases hg p hs with rfl | rfl | rfl | rfl <;> omega
  have hsum : (∑ _i : I, 2 : ℕ) ≤ ∑ i, (x i + (if x i = 0 then 2 else 0)) := by
    refine sum_le_sum fun i _ => ?_
    obtain ⟨n,hn⟩ := he i
    unfold x
    split <;> omega
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul] at hsum
  change 2 * Fintype.card I ≤ (∑ i, x i) + 2
  omega

variable (hR : ∀ p, p.1 ≠ (R p).1)

include hR in
/-- If every flow gives the two consecutive ports the same value,
one row omits both outer sides. -/
theorem omitted_pair (hf : SplitRows (k := 1) R 2 f) (p : E × Bool)
    (hp : ∀ z : E → Tint, (∀ e, z e ≠ 0) →
      (∀ S : Finset (E × Bool), (∀ q, q ∈ S ↔ R q ∈ S) → ∑ q ∈ S, z q.1 = 0) →
      z p.1 = z (R p).1) :
    ∃ i : Fin 3, f i (R.symm p) = 0 ∧ f i (R p) = 0 := by
  have even (i : Fin 3) : Even (f i (R.symm p) + f i (R p)) := by
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨z,hz,hs,he⟩ := read_rows hR hf i j (Ne.symm hj)
    exact passage_even he p (hp z hz hs)
  by_contra! hn
  have low : (∑ _i : Fin 3, 2 : ℕ) ≤ ∑ i, (f i (R.symm p) + f i (R p)) := by
    refine sum_le_sum ?_
    intro i _
    obtain ⟨n,h⟩ := even i
    have := hn i
    omega
  rw [sum_add_distrib] at low
  have hi := hf.2.2.2.2 (R.symm p)
  have hj := hf.2.2.2.2 (R p)
  have h : (6 : ℕ) ≤ 2 * 1 + 2 * 1 := by
    simpa using low.trans (Nat.add_le_add hi hj)
  omega

variable (a : Fin 4 → E × Bool)
    (heq : ∀ z : E → Tint, (∀ e, z e ≠ 0) →
      (∀ S : Finset (E × Bool), (∀ q, q ∈ S ↔ R q ∈ S) → ∑ q ∈ S, z q.1 = 0) →
      ∀ i, z (a i).1 = z (R (a i)).1)
    (hcut : ∀ i j, i ≠ j → ∃ g : E → Bool, PathSubtour.Nonconstant g ∧
      ∀ p, g p.1 ≠ g (R p).1 →
        p = R.symm (a i) ∨ p = R (a i) ∨ p = R.symm (a j) ∨ p = R (a j))

include heq hcut

include hR in
/-- Four pairs force two omissions in the same row and hence an empty cut. -/
theorem no_three : ¬ SplitCover R 1 := by
  rintro ⟨f,hf⟩
  choose r hr using fun i => omitted_pair hR hf (a i) (fun z hn hs => heq z hn hs i)
  have hn : ¬ Function.Injective r := by
    intro h
    have := Fintype.card_le_of_injective _ h
    simp at this
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨i,j,hij,hne⟩ := hn
  obtain ⟨g,⟨u,v,hu⟩,hg⟩ := hcut i j hne
  apply hu
  refine hf.2.2.1 (r i) g ?_ u v
  intro p hp
  have h := (mem_filter.mp hp).2
  change g p.1 = g (R p).1
  by_contra hs
  rcases hg p hs with rfl | rfl | rfl | rfl
  · exact (Nat.ne_of_gt h) (hr i).1
  · exact (Nat.ne_of_gt h) (hr i).2
  · rw [hij] at h
    exact (Nat.ne_of_gt h) (hr j).1
  rw [hij] at h
  exact (Nat.ne_of_gt h) (hr j).2

/-- Even the upper bound on the aggregate counts is impossible.
Each path must have at least two steps. -/
theorem no_budget [Nontrivial E] {V : Type} [Fintype V] [DecidableEq V] (r : V)
    (L : E → List V) (hd : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hl : ∀ v, ∃ e, v ∈ L e) (hn : ∀ e, 3 ≤ (L e).length) (hu : ∀ e, (L e).Nodup)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = (∑ e, line c (L e)) + portSum r L R c / 2) :
    ¬ WalkBudget x 1 := by
  intro hw
  have h4 := CyclePorts.four_of_feasible R r L hd hl
    (fun i => by have := hn i; omega) hx hv
  have hloop := CyclePorts.loopless_of_four R h4
  have hp := (walk_budget_iff_list_ports r L hu hd hl (fun i => by have := hn i; omega)
    hloop hx hv).mp hw
  exact no_three hloop a heq hcut (hp.split_of_long hloop (fun i => by have := hn i; omega))

#print axioms no_budget

end RailBridge.CapWord.Klein
