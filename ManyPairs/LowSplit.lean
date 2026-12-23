import ManyPairs.ParityRates
import ManyPairs.Split
import CycleMidpoint.Blocks

/-!
# Low rates on separate edge pairs

Split each marked pair and give its connector the sum of the two edge rates.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V}

omit [Fintype V] [DecidableEq J] in
private theorem low_split_rate_bound
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (p : E → ℕ) (a : ℕ) (hcap : ∀ e, p e ≤ 2 * a)
    (horig : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      4 * a ≤ ∑ e, p e * jump (f (g e).1) (f (g e).2))
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (hpair : ∀ j, (∑ e ∈ M j, p e) ≤ 2 * a)
    (f : V ⊕ J → Bool) (t : E ⊕ J)
    (ht : f (manySplit g v M t).1 ≠ f (manySplit g v M t).2) :
    2 * Sum.elim p (fun j => ∑ e ∈ M j, p e) t ≤
      ∑ z, Sum.elim p (fun j => ∑ e ∈ M j, p e) z *
        jump (f (manySplit g v M z).1) (f (manySplit g v M z).2) := by
  let b (j : J) := ∑ e ∈ M j, p e
  let r (u : V) := f (.inl u)
  let delta (e : E) (u : V) :=
    jump (f (manySplitVertex v M e u)) (f (.inl u))
  let physical (e : E) :=
    jump (f (manySplit g v M (.inl e)).1) (f (manySplit g v M (.inl e)).2)
  let connector (j : J) := jump (f (.inl (v j))) (f (.inr j))
  have hchange (e : E) (u : V) :
      delta e u = ∑ j, if v j = u ∧ e ∈ M j then connector j else 0 := by
    unfold delta manySplitVertex
    split
    · next h =>
      have hk := (mem_filter.mp h.choose_spec).2
      rw [sum_eq_single h.choose]
      · have hjump : ∀ x y : Bool, jump x y = jump y x := by decide
        simpa [connector, hk] using hjump (f (.inr h.choose)) (f (.inl u))
      · intro j _ hj
        have hn : ¬(v j = u ∧ e ∈ M j) := by
          intro hmem
          exact hj (marksAt_unique v M hd h.choose_spec
            (mem_filter.mpr ⟨mem_univ _, hmem⟩)).symm
        simp [hn]
      · simp
    · next h =>
      have hz : jump (f (.inl u)) (f (.inl u)) = 0 := by simp [jump]
      rw [hz]
      symm
      apply sum_eq_zero
      intro j _
      have hn : ¬(v j = u ∧ e ∈ M j) := by
        intro hmem
        exact h ⟨j, mem_filter.mpr ⟨mem_univ _, hmem⟩⟩
      simp [hn]
  have hinc (j : J) :
      (∑ e, ((if v j = (g e).1 ∧ e ∈ M j then p e * connector j else 0) +
        (if v j = (g e).2 ∧ e ∈ M j then p e * connector j else 0))) =
        b j * connector j := by
    calc
      _ = ∑ e, if e ∈ M j then p e * connector j else 0 := by
        apply sum_congr rfl
        intro e _
        by_cases he : e ∈ M j
        · have hs := (hm j).1 he
          rw [CycleMidpoint.star_iff hl] at hs
          rcases hs with hs | hs
          · have hn : v j ≠ (g e).2 := fun h => hl e (hs.trans h)
            simp [he, hs, hn]
          · have hn : v j ≠ (g e).1 := fun h => hl e (h.symm.trans hs.symm)
            simp [he, hs, hn]
        · simp [he]
      _ = b j * connector j := by
        unfold b
        rw [show (∑ e, if e ∈ M j then p e * connector j else 0) =
            ∑ e ∈ M j, p e * connector j by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]]
        rw [sum_mul]
  have htally :
      (∑ e, p e * (delta e (g e).1 + delta e (g e).2)) =
        ∑ j, b j * connector j := by
    simp_rw [hchange, mul_add, mul_sum]
    simp_rw [mul_ite, mul_zero]
    rw [sum_add_distrib, sum_comm]
    rw [sum_comm (f := fun e j =>
      if v j = (g e).2 ∧ e ∈ M j then p e * connector j else 0)]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sum_add_distrib]
    exact hinc j
  have htotal :
      (∑ z, Sum.elim p b z *
        jump (f (manySplit g v M z).1) (f (manySplit g v M z).2)) =
        (∑ e, p e * physical e) + ∑ j, b j * connector j := by
    rw [Fintype.sum_sum_type]
    rfl
  have hproject :
      (∑ e, p e * jump (r (g e).1) (r (g e).2)) ≤
        (∑ e, p e * physical e) + ∑ j, b j * connector j := by
    have hbool : ∀ x y z w : Bool,
        jump x y ≤ jump z w + jump z x + jump w y := by decide
    calc
      _ ≤ ∑ e, p e * (physical e + delta e (g e).1 + delta e (g e).2) := by
        apply sum_le_sum
        intro e _
        exact Nat.mul_le_mul_left (p e) (hbool (r (g e).1) (r (g e).2)
          (f (manySplitVertex v M e (g e).1))
          (f (manySplitVertex v M e (g e).2)))
      _ = (∑ e, p e * physical e) +
          ∑ e, p e * (delta e (g e).1 + delta e (g e).2) := by
        simp_rw [mul_add, sum_add_distrib]
        rw [add_assoc]
      _ = _ := congrArg (fun z => (∑ e, p e * physical e) + z) htally
  have hphys_nonneg (e : E) : 0 ≤ p e * physical e := Nat.zero_le _
  have hconn_nonneg (j : J) : 0 ≤ b j * connector j := Nat.zero_le _
  change 2 * Sum.elim p b t ≤ ∑ z, Sum.elim p b z *
    jump (f (manySplit g v M z).1) (f (manySplit g v M z).2)
  rw [htotal]
  by_cases hnon : PathSubtour.Nonconstant r
  · have hB : Sum.elim p b t ≤ 2 * a := by
      rcases t with e | j
      · exact hcap e
      · exact hpair j
    exact (by omega : 2 * Sum.elim p b t ≤ 4 * a).trans
      ((horig r hnon).trans hproject)
  have hbase (x y : V) : r x = r y := by
    by_cases hxy : r x = r y
    · exact hxy
    · exact (hnon ⟨x, y, hxy⟩).elim
  rcases t with e | j
  · have hphysical : physical e = 1 := by simp [physical, jump, ht]
    have hlocal : 1 ≤ delta e (g e).1 + delta e (g e).2 := by
      have hbool (x y z : Bool) (hxy : x ≠ y) :
          1 ≤ jump x z + jump y z := by
        cases x <;> cases y <;> cases z <;> simp_all [jump]
      change 1 ≤ jump (f (manySplitVertex v M e (g e).1)) (r (g e).1) +
        jump (f (manySplitVertex v M e (g e).2)) (r (g e).2)
      rw [hbase (g e).2 (g e).1]
      exact hbool (f (manySplitVertex v M e (g e).1))
        (f (manySplitVertex v M e (g e).2)) (r (g e).1) ht
    have hp_phys : p e ≤ ∑ z, p z * physical z := by
      rw [show p e = p e * physical e by rw [hphysical, mul_one]]
      exact single_le_sum (fun z _ => hphys_nonneg z) (mem_univ e)
    have hp_conn : p e ≤ ∑ i, b i * connector i := by
      calc
        p e ≤ p e * (delta e (g e).1 + delta e (g e).2) := by
          simpa only [mul_one] using Nat.mul_le_mul_left (p e) hlocal
        _ ≤ ∑ z, p z * (delta z (g z).1 + delta z (g z).2) :=
          single_le_sum
            (f := fun z => p z * (delta z (g z).1 + delta z (g z).2))
            (fun z _ => Nat.zero_le _) (mem_univ e)
        _ = _ := htally
    change 2 * p e ≤ _
    omega
  · have hjcross : f (.inr j) ≠ r (v j) := by
      intro h
      exact ht (by simpa [manySplit, r] using h.symm)
    have hjump_symm : ∀ x y : Bool, jump x y = jump y x := by decide
    have hedge (e : E) (he : e ∈ M j) :
        2 ≤ physical e + delta e (g e).1 + delta e (g e).2 := by
      have hs := (hm j).1 he
      rw [CycleMidpoint.star_iff hl] at hs
      have hbool (x y z : Bool) (hx : x ≠ z) :
          2 ≤ jump x y + jump x z + jump y z := by
        cases x <;> cases y <;> cases z <;> simp_all [jump]
      rcases hs with hs | hs
      · have hmark : manySplitVertex v M e (g e).1 = .inr j :=
          (manySplitVertex_eq_inr_iff v M hd e _ j).mpr ⟨hs.symm, he⟩
        have hcross : f (.inr j) ≠ r (g e).1 := by
          rw [hs]
          exact hjcross
        simpa only [physical, delta, manySplit, hmark, r,
          hbase (g e).2 (g e).1, hjump_symm, add_comm, add_left_comm, add_assoc] using
          hbool (f (.inr j)) (f (manySplitVertex v M e (g e).2))
            (f (.inl (g e).1)) hcross
      · have hmark : manySplitVertex v M e (g e).2 = .inr j :=
          (manySplitVertex_eq_inr_iff v M hd e _ j).mpr ⟨hs.symm, he⟩
        have hcross : f (.inr j) ≠ r (g e).2 := by
          rw [hs]
          exact hjcross
        have hb := hbool (f (.inr j)) (f (manySplitVertex v M e (g e).1))
          (f (.inl (g e).2)) hcross
        simpa only [physical, delta, manySplit, hmark, r,
          hbase (g e).1 (g e).2, hjump_symm, add_comm, add_left_comm, add_assoc] using hb
    have hsum : 2 * b j ≤
        (∑ e ∈ M j, p e * physical e) +
          ∑ e ∈ M j, p e * (delta e (g e).1 + delta e (g e).2) := by
      unfold b
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun e he => by
        rw [mul_add]
        have hmul := Nat.mul_le_mul_left (p e) (hedge e he)
        simpa only [mul_add, mul_comm, add_assoc] using hmul
    have hphys : (∑ e ∈ M j, p e * physical e) ≤ ∑ e, p e * physical e :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hphys_nonneg e)
    have hchanges : (∑ e ∈ M j, p e *
        (delta e (g e).1 + delta e (g e).2)) ≤ ∑ i, b i * connector i := by
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun e _ _ => Nat.zero_le _)).trans_eq htally
    change 2 * b j ≤ _
    omega

/-- Prescribe edge rates and the separation rates of distinct incident pairs. -/
theorem low_pairs_rates
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (p : E → ℕ) (a : ℕ) (ha : 0 < a) (hcap : ∀ e, p e ≤ 2 * a)
    (horig : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      4 * a ≤ ∑ e, p e * jump (f (g e).1) (f (g e).2))
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (hpair : ∀ j, (∑ e ∈ M j, p e) ≤ 2 * a) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3 * (a * q)) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) ∧
      ∀ j, (∑ i, if Odd (X i ∩ M j).card then 1 else 0) =
        q * ∑ e ∈ M j, p e := by
  let b (j : J) := ∑ e ∈ M j, p e
  let B : E ⊕ J → ℕ := Sum.elim p b
  obtain ⟨q, hq, D, hD, hfreq⟩ := parity_rates
    (manySplit_loopless hl v M) (3 * a) (by omega) B
    (fun t => by
      have hBt : B t ≤ 2 * a := by
        rcases t with e | j
        · exact hcap e
        · exact hpair j
      omega)
    (fun f t ht => low_split_rate_bound hl p a hcap horig v M hm hd hpair f t ht)
  let X i := univ.filter fun e => Sum.inl e ∈ D i
  refine ⟨q, hq, ?_⟩
  rw [← mul_assoc]
  refine ⟨X, fun i => manySplit_project_edges (D i) v M (hD i), ?_, ?_⟩
  · intro e
    simpa only [X, mem_filter, mem_univ, true_and, B, Sum.elim_inl] using hfreq (.inl e)
  · intro j
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (hfreq (.inr j))
    exact if_congr
      (manySplit_project_pair (D i) hl v M (fun j => (hm j).1) hd (hD i) j).symm rfl rfl

#print axioms low_pairs_rates

end
end RailBridge.Paired
