import EdgePriceSum

/-!
# Circuit mergers with free exchanges

At a free site the two opposite cities have a fixed edge between them.
A change of pairs there preserves connectivity. At each other site one
choice can be necessary to join two circuits.
-/

namespace CircuitSwitch

open Finset TSPRealTours

noncomputable section

variable {V M A : Type} [Fintype M] [Fintype A]

def cutCost (f : V → Bool) (u v : V) : ℝ := if f u = f v then 0 else 1

theorem cutCost_symm (f : V → Bool) (u v : V) : cutCost f u v = cutCost f v u :=
  if_congr eq_comm rfl rfl

theorem cutCost_nonneg (f : V → Bool) (u v : V) : 0 ≤ cutCost f u v := by
  unfold cutCost
  split <;> norm_num

theorem cutCost_eq {f : V → Bool} {u v : V} : cutCost f u v = 0 ↔ f u = f v := by
  simp [cutCost]

/-- The price difference between the two choices. -/
def pairDelta (r : Fin 4 → V) (c : V → V → ℝ) : ℝ :=
  pairPrice r true c - pairPrice r false c

variable [Fintype V] [DecidableEq V] [Nontrivial V] {P : (V → V → ℝ) → ℝ}

/-- Choose pairs at the merger sites once. All choices at the free sites give
tours, with an exact price formula for every symmetric table. -/
theorem EdgeSum.exchange (hp : EdgeSum P)
    (r : M → Fin 4 → V) (s : A → Fin 4 → V)
    (hr : ∀ i, Function.Injective (r i)) (hs : ∀ i, Function.Injective (s i))
    (hd : ∀ p : V → ℝ, P (fun u v => p u + p v) = 2 * ∑ v, p v)
    (hpos : ∀ c, (∀ u v, c u v = c v u) → (∀ u v, 0 ≤ c u v) →
      (∑ i, pairPrice (r i) false c) +
        (∑ i, (pairPrice (s i) false c + c (s i 0) (s i 2))) ≤ P c)
    (hc : ∀ f : V → Bool, P (cutCost f) = 0 →
      (∀ i, f (r i 0) = f (r i 2)) → ∀ u v, f u = f v)
    (a : V) :
    ∃ d : M → Bool, ∀ b : A → Bool, ∃ l, IsTour a l ∧
      ∀ c, (∀ u v, c u v = c v u) →
        pathCost c a l a = P c + (∑ i, if d i then pairDelta (r i) c else 0) +
          ∑ i, if b i then pairDelta (s i) c else 0 := by
  classical
  let u : M ⊕ A → Fin 4 → V := Sum.elim r s
  let Q (c : V → V → ℝ) := ∑ i, pairPrice (u i) false c
  have hu : ∀ i, Function.Injective (u i) := by
    rintro (i | i)
    · exact hr i
    · exact hs i
  have hq : EdgeSum Q := by
    apply EdgeSum.sum (p := fun i c => pairPrice (u i) false c)
    intro i
    exact (EdgeSum.edge ((hu i).ne (by decide : (0 : Fin 4) ≠ 3))).add
      (EdgeSum.edge ((hu i).ne (by decide : (2 : Fin 4) ≠ 1)))
  have hle (c) (hsym : ∀ u v, c u v = c v u) (hn : ∀ u v, 0 ≤ c u v) :
      Q c + (∑ i, c (s i 0) (s i 2)) ≤ P c := by
    simpa only [Q,u,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,add_assoc]
      using hpos c hsym hn
  obtain ⟨F,_,e,he,heq⟩ := hp.sub hq (fun c hsym hn =>
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => hn _ _)).trans (hle c hsym hn))
  have hdeg (b : M ⊕ A → Bool) (p : V → ℝ) :
      pairedCost u e b (fun v w => p v + p w) = 2 * ∑ v, p v := by
    rw [pairedCost,heq (fun v w => p v + p w) (fun _ _ => add_comm _ _)]
    simp only [hd,Q,pairPrice_potential,sub_add_cancel]
  have hfixed (f : V → Bool) (hf : Fixed e f) : P (cutCost f) = Q (cutCost f) := by
    have h := heq _ (cutCost_symm f)
    have hz : ∑ k, cutCost f (e k).1 (e k).2 = 0 :=
      sum_eq_zero fun k _ => cutCost_eq.mpr (hf k)
    exact sub_eq_zero.mp (h.symm.trans hz)
  let o : M ⊕ A → Bool := fun _ => false
  have hj (f) (hf : Honors u e o f) (hflat : ∀ i ∈ univ, Flat (f ∘ u i)) :
      ∀ v w, f v = f w := by
    apply hc
    · rw [hfixed f hf.1]
      apply sum_eq_zero
      intro i _
      have ht : Pairs false (f ∘ u i) := hf.2 i
      simp only [Pairs,Bool.false_eq_true,if_false,Function.comp_apply] at ht
      simp [pairPrice,cutCost,ht.1,ht.2]
    exact fun i => (hflat (.inl i) (mem_univ _)).2.1
  obtain ⟨d,hjoin,_⟩ := (balanced_of_degrees o (hdeg o)).merge univ o hj
  refine ⟨fun i => d (.inl i),fun b => ?_⟩
  let b' := Sum.elim (fun i => d (.inl i)) b
  have hj' : Joined u e b' := by
    intro f hf
    refine hjoin f ⟨hf.1,?_⟩
    rintro (i | i)
    · exact hf.2 (.inl i)
    have hb := hle _ (cutCost_symm f) (cutCost_nonneg f)
    rw [hfixed f hf.1] at hb
    have hz : cutCost f (s i 0) (s i 2) = 0 := by
      have hp := single_le_sum (f := fun j => cutCost f (s j 0) (s j 2))
        (fun _ _ => cutCost_nonneg _ _ _) (mem_univ i)
      linarith [cutCost_nonneg f (s i 0) (s i 2)]
    exact ((hf.2 (.inr i)).flat_iff.mpr (cutCost_eq.mp hz)).pairs _
  obtain ⟨l,hl,ho⟩ := hj'.tour (hdeg b') he hu a
  refine ⟨l,hl,fun c hsym => ?_⟩
  have hprice (i) : pairPrice (u i) (b' i) c = pairPrice (u i) false c +
      (if b' i then pairDelta (u i) c else 0) := by
    cases b' i <;> simp [pairDelta]
  rw [ho c hsym,pairedCost,heq _ hsym]
  simp only [hprice,sum_add_distrib,Q]
  rw [← add_assoc,sub_add_cancel,Fintype.sum_sum_type]
  simp only [u,b',Sum.elim_inl,Sum.elim_inr,add_assoc]

#print axioms EdgeSum.exchange

end
end CircuitSwitch
