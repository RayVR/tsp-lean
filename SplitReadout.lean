import SplitPatterns

/-!
# Incidence readout on a split graph

An even edge set on the split graph gives port bits on the root and the children.
The inactive root bits are zero. The root bits have an even sum.
Each child has an even port sum.
Its internal edge shows the parity of ports zero and one.
-/

namespace CutParityLaw

open Finset

noncomputable section

/-- Read root and child port bits from an even edge set on the split graph. -/
theorem split_readout {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hint : Function.Bijective (pinList u e)) (k : Fin 3)
    (X : B ⊕ I ⊕ ↥(activeRoot k) → Bool)
    (he : ∀ v, Even ((univ.filter fun a => dartSite (splitEdges u e k) a = v ∧ X a.1 = true).card)) :
    ∃ (p : Fin 4 → Bool) (q : I → Fin 4 → Bool),
      (∀ j, j ∉ activeRoot k → p j = false) ∧
      (∀ j : ↥(activeRoot k), p j.val = X (.inr (.inr j))) ∧
      (∀ j, q (u j).1 (u j).2 = p j) ∧
      (∀ b, q (e b).1.1 (e b).1.2 = X (.inl b) ∧ q (e b).2.1 (e b).2.2 = X (.inl b)) ∧
      Even (∑ j, (p j).toNat) ∧ (∀ i, Even (∑ j, (q i j).toNat)) ∧
      (∀ i, (q i 0 ≠ q i 1 ↔ X (.inr (.inl i)) = true)) := by
  let p : Fin 4 → Bool := fun j =>
    if h : j ∈ activeRoot k then X (.inr (.inr ⟨j, h⟩)) else false
  let ePin : (Fin 4 ⊕ B × Bool) ≃ I × Fin 4 := Equiv.ofBijective (pinList u e) hint
  let valPin : Fin 4 ⊕ B × Bool → Bool
    | .inl j => p j
    | .inr (b, _) => X (.inl b)
  let q : I → Fin 4 → Bool := fun i j => valPin (ePin.symm (i, j))
  have hp_off : ∀ j, j ∉ activeRoot k → p j = false := by
    intro j hj
    simp [p, hj]
  have hp_on : ∀ j : ↥(activeRoot k), p j.val = X (.inr (.inr j)) := by
    intro j
    simp [p, j.property]
  have hq_u : ∀ j, q (u j).1 (u j).2 = p j := by
    intro j
    have hu : ((u j).1, (u j).2) = ePin (.inl j) := rfl
    change valPin (ePin.symm ((u j).1, (u j).2)) = p j
    rw [hu, ePin.symm_apply_apply]
  have hq_e : ∀ b, q (e b).1.1 (e b).1.2 = X (.inl b) ∧ q (e b).2.1 (e b).2.2 = X (.inl b) := by
    intro b
    constructor
    · have h1 : ((e b).1.1, (e b).1.2) = ePin (.inr (b, false)) := rfl
      change valPin (ePin.symm ((e b).1.1, (e b).1.2)) = X (.inl b)
      rw [h1, ePin.symm_apply_apply]
    · have h2 : ((e b).2.1, (e b).2.2) = ePin (.inr (b, true)) := rfl
      change valPin (ePin.symm ((e b).2.1, (e b).2.2)) = X (.inl b)
      rw [h2, ePin.symm_apply_apply]
  have hcount (a : Option (I × Bool) → ℕ) :
      ∑ d : (B ⊕ I ⊕ ↥(activeRoot k)) × Bool,
          (X d.1).toNat * a (dartSite (splitEdges u e k) d) =
        (∑ j : Fin 4, (p j).toNat) * a none +
        ∑ i : I, (X (.inr (.inl i))).toNat * (a (some (i, false)) + a (some (i, true))) +
        ∑ t : I × Fin 4, (q t.1 t.2).toNat * a (some (splitPort t)) := by
    have hq_sum :
        ∑ t : I × Fin 4, (q t.1 t.2).toNat * a (some (splitPort t)) =
          (∑ j : Fin 4, (p j).toNat * a (some (splitPort (u j)))) +
          ∑ b : B, ((X (.inl b)).toNat * a (some (splitPort (e b).2)) +
            (X (.inl b)).toNat * a (some (splitPort (e b).1))) := by
      calc
        ∑ t : I × Fin 4, (q t.1 t.2).toNat * a (some (splitPort t))
          = ∑ x : Fin 4 ⊕ B × Bool,
              (q (ePin x).1 (ePin x).2).toNat * a (some (splitPort (ePin x))) :=
            (Equiv.sum_comp ePin _).symm
        _ = _ := by
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
          simp only [Fintype.sum_bool, ePin, Equiv.ofBijective_apply, pinList, hq_u]
          congr 1
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [(hq_e b).1, (hq_e b).2]
    have hroot_sum (f : Fin 4 → ℕ) :
        ∑ j : ↥(activeRoot k), (X (.inr (.inr j))).toNat * f j.val =
          ∑ j : Fin 4, (p j).toNat * f j := by
      calc
        ∑ j : ↥(activeRoot k), (X (.inr (.inr j))).toNat * f j.val
          = ∑ j : ↥(activeRoot k), (p j.val).toNat * f j.val := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hp_on j]
        _ = ∑ j ∈ activeRoot k, (p j).toNat * f j :=
            Finset.sum_coe_sort (activeRoot k) (fun j => (p j).toNat * f j)
        _ = ∑ j : Fin 4, (p j).toNat * f j := by
            refine Finset.sum_subset (subset_univ _) fun j _ hj => ?_
            rw [hp_off j hj]
            simp
    have hchild_sum :
        ∑ i : I, ((X (.inr (.inl i))).toNat * a (some (i, true)) +
            (X (.inr (.inl i))).toNat * a (some (i, false))) =
          ∑ i : I, (X (.inr (.inl i))).toNat * (a (some (i, false)) + a (some (i, true))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, dartSite, ↓reduceIte, Bool.false_eq_true]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [splitEdges]
    rw [hchild_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hroot_sum (fun j => a (some (splitPort (u j)))), hroot_sum (fun _ => a none),
      ← Finset.sum_mul, hq_sum, Finset.sum_add_distrib]
    ring
  have he_ind (v : Option (I × Bool)) :
      Even (
        (∑ j : Fin 4, (p j).toNat) * (if none = v then 1 else 0) +
        ∑ i : I, (X (.inr (.inl i))).toNat *
          ((if some (i, false) = v then 1 else 0) + (if some (i, true) = v then 1 else 0)) +
        ∑ t : I × Fin 4, (q t.1 t.2).toNat * (if some (splitPort t) = v then 1 else 0)) := by
    rw [← hcount (fun w => if w = v then 1 else 0)]
    have hcard :
        (univ.filter fun d : (B ⊕ I ⊕ ↥(activeRoot k)) × Bool =>
            dartSite (splitEdges u e k) d = v ∧ X d.1 = true).card =
          ∑ d : (B ⊕ I ⊕ ↥(activeRoot k)) × Bool,
            (X d.1).toNat * (if dartSite (splitEdges u e k) d = v then 1 else 0) := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h1 : dartSite (splitEdges u e k) d = v <;> cases X d.1 <;> simp [h1]
    rw [← hcard]
    exact he v
  have hp_even : Even (∑ j : Fin 4, (p j).toNat) := by
    simpa using he_ind none
  have hfalse (i : I) :
      Even ((X (.inr (.inl i))).toNat + ((q i 0).toNat + (q i 1).toNat)) := by
    have h := he_ind (some (i, false))
    rw [Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_four, splitPort, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, decide_false, decide_true, Option.some.injEq,
      Prod.mk.injEq, and_true, and_false, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add,
      reduceCtorEq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ] at h
    simpa [mul_ite] using h
  have htrue (i : I) :
      Even ((X (.inr (.inl i))).toNat + ((q i 2).toNat + (q i 3).toNat)) := by
    have h := he_ind (some (i, true))
    rw [Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_four, splitPort, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, decide_false, decide_true, Option.some.injEq,
      Prod.mk.injEq, and_true, and_false, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add,
      reduceCtorEq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ] at h
    simpa [mul_ite] using h
  have hq_even : ∀ i, Even (∑ j : Fin 4, (q i j).toNat) := by
    intro i
    have hf := (Nat.even_iff.mp (hfalse i))
    have ht := (Nat.even_iff.mp (htrue i))
    rw [Fin.sum_univ_four, Nat.even_iff]
    omega
  have hq_split : ∀ i, (q i 0 ≠ q i 1 ↔ X (.inr (.inl i)) = true) := by
    intro i
    have hf := Nat.even_iff.mp (hfalse i)
    cases h0 : q i 0 <;> cases h1 : q i 1 <;> cases hx : X (.inr (.inl i)) <;> simp_all
  exact ⟨p, q, hp_off, hp_on, hq_u, hq_e, hp_even, hq_even, hq_split⟩

#print axioms split_readout

/-- The three pair differences at each child suffice for the output law.
There is no condition on the mean of an internal edge before the coin flip. -/
theorem port_samples {I B Ω : Type} [Fintype B] [DecidableEq B] [Fintype Ω]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (k : Fin 3) (μ : Ω → ℝ) (Y : Ω → B → Bool)
    (hμ : ∀ w, 0 ≤ μ w) (hsum : ∑ w, μ w = 1)
    (p : Ω → Fin 4 → Bool) (q : Ω → I → Fin 4 → Bool)
    (hp_even : ∀ w, Even (∑ j, (p w j).toNat))
    (hp_off : ∀ w j, j ∉ activeRoot k → p w j = false)
    (hp_bit : ∀ j ∈ activeRoot k, (∑ w, if p w j then μ w else 0) = 2 / 3)
    (hq_u : ∀ w j, q w (u j).1 (u j).2 = p w j)
    (hq_e : ∀ w b, q w (e b).1.1 (e b).1.2 = Y w b ∧ q w (e b).2.1 (e b).2.2 = Y w b)
    (hq_even : ∀ w i, Even (∑ j, (q w i j).toNat))
    (h1 : ∀ i, (∑ w, if q w i 0 ≠ q w i 1 then μ w else 0) = 2 / 3)
    (h2 : ∀ i, (∑ w, if q w i 0 ≠ q w i 2 then μ w else 0) ≤ 2 / 3)
    (h3 : ∀ i, (∑ w, if q w i 0 ≠ q w i 3 then μ w else 0) ≤ 2 / 3) :
    let ν := fun x : Ω × Bool => μ x.1 / 2
    let S := fun x : Ω × Bool => univ.filter fun b => (Y x.1 b ^^ x.2) = true
    ∃ (r : Ω × Bool → Pattern) (t : Ω × Bool → I → Pattern),
      (∀ x, 0 ≤ ν x) ∧ (∑ x, ν x = 1) ∧ Projects ν r (corner k) ∧
      (∀ i, ∃ w, Projects ν (fun x => t x i) w ∧
        Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 ≤ 2 / 3) ∧
      (∀ b, (∑ x, if b ∈ S x then ν x else 0) = 1 / 2) ∧
      (∀ x, (∀ j, parity (t x (u j).1) (u j).2 = parity (r x) j) ∧
        (∀ b, (parity (t x (e b).1.1) (e b).1.2 = true ↔ b ∈ S x) ∧
          (parity (t x (e b).2.1) (e b).2.2 = true ↔ b ∈ S x))) := by
  obtain ⟨r, hr_par, hr_proj⟩ :=
    anchored_pattern k μ hμ hsum p hp_even hp_off hp_bit
  have hchild : ∀ i : I, ∃ (ti : Ω × Bool → Pattern) (wi : Fin 4 → Bool → ℝ),
      (∀ x j, parity (ti x) j = (q x.1 i j ^^ x.2)) ∧
      Projects (fun x : Ω × Bool => μ x.1 / 2) ti wi ∧
      Complementary wi ∧ FeasibleRegion wi ∧ xorMass wi 0 3 ≤ 2 / 3 :=
    fun i => by
      obtain ⟨ti, wi, ht, hw, hc, hf, hx, _⟩ :=
        half_pattern μ hμ hsum (fun w => q w i) (fun w => hq_even w i) (h1 i) (h2 i) (h3 i)
      exact ⟨ti, wi, ht, hw, hc, hf, hx⟩
  choose t_i w_i ht_par ht_proj ht_comp ht_feas ht_xor using hchild
  let t : Ω × Bool → I → Pattern := fun x i => t_i i x
  refine ⟨r, t, ?_, ?_, hr_proj, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    linarith [hμ x.1]
  · dsimp only
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, add_halves]
    exact hsum
  · intro i
    exact ⟨w_i i, ht_proj i, ht_comp i, ht_feas i, ht_xor i⟩
  · intro b
    dsimp only
    rw [Fintype.sum_prod_type]
    have hinner (w : Ω) :
        (∑ c : Bool,
            if b ∈ univ.filter (fun b' => (Y w b' ^^ c) = true) then μ w / 2 else 0) =
          μ w / 2 := by
      simp only [mem_filter, mem_univ, true_and, Fintype.sum_bool]
      cases Y w b <;> simp
    simp_rw [hinner]
    rw [← sum_div, hsum]
  · intro x
    refine ⟨?_, ?_⟩
    · intro j
      dsimp only [t]
      rw [ht_par (u j).1 x (u j).2, hq_u x.1 j, hr_par x j]
    · intro b
      dsimp only [t]
      constructor
      · rw [ht_par (e b).1.1 x (e b).1.2, (hq_e x.1 b).1]
        simp
      · rw [ht_par (e b).2.1 x (e b).2.2, (hq_e x.1 b).2]
        simp

/-- Make pattern samples for the root and each child from even edge sets on the split graph. -/
theorem split_samples {I B Ω : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype Ω]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hint : Function.Bijective (pinList u e)) (k : Fin 3)
    (μ : Ω → ℝ) (Y : Ω → B ⊕ I ⊕ ↥(activeRoot k) → Bool)
    (hμ : ∀ w, 0 ≤ μ w) (hsum : ∑ w, μ w = 1)
    (he : ∀ w v, Even ((univ.filter fun a =>
        dartSite (splitEdges u e k) a = v ∧ Y w a.1 = true).card))
    (hmean : ∀ b, (∑ w, if Y w b then μ w else 0) = 2 / 3) :
    let ν := fun x : Ω × Bool => μ x.1 / 2
    let S := fun x : Ω × Bool => univ.filter fun b => (Y x.1 (.inl b) ^^ x.2) = true
    ∃ (r : Ω × Bool → Pattern) (t : Ω × Bool → I → Pattern),
      (∀ x, 0 ≤ ν x) ∧ (∑ x, ν x = 1) ∧ Projects ν r (corner k) ∧
      (∀ i, ∃ w, Projects ν (fun x => t x i) w ∧
        Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 ≤ 2 / 3) ∧
      (∀ b, (∑ x, if b ∈ S x then ν x else 0) = 1 / 2) ∧
      (∀ x, (∀ j, parity (t x (u j).1) (u j).2 = parity (r x) j) ∧
        (∀ b, (parity (t x (e b).1.1) (e b).1.2 = true ↔ b ∈ S x) ∧
          (parity (t x (e b).2.1) (e b).2.2 = true ↔ b ∈ S x))) := by
  have hread : ∀ w : Ω, ∃ (p : Fin 4 → Bool) (q : I → Fin 4 → Bool),
      (∀ j, j ∉ activeRoot k → p j = false) ∧
      (∀ j : ↥(activeRoot k), p j.val = Y w (.inr (.inr j))) ∧
      (∀ j, q (u j).1 (u j).2 = p j) ∧
      (∀ b, q (e b).1.1 (e b).1.2 = Y w (.inl b) ∧ q (e b).2.1 (e b).2.2 = Y w (.inl b)) ∧
      Even (∑ j, (p j).toNat) ∧ (∀ i, Even (∑ j, (q i j).toNat)) ∧
      (∀ i, (q i 0 ≠ q i 1 ↔ Y w (.inr (.inl i)) = true)) :=
    fun w => split_readout hint k (Y w) (he w)
  choose p q hp_off hp_on hq_u hq_e hp_even hq_even hq_split using hread
  have hp_bit : ∀ j ∈ activeRoot k, (∑ w, if p w j then μ w else 0) = 2 / 3 := by
    intro j hj
    have h1 : ∀ w, p w j = Y w (.inr (.inr ⟨j, hj⟩)) := fun w => hp_on w ⟨j, hj⟩
    simpa [h1] using hmean (.inr (.inr ⟨j, hj⟩))
  have hq_bit (i : I) (j : Fin 4) :
      (∑ w, if q w i j then μ w else 0) = 0 ∨
      (∑ w, if q w i j then μ w else 0) = 2 / 3 := by
    obtain ⟨s, hs⟩ := hint.surjective (i, j)
    rcases s with m | ⟨b, side⟩
    · have hu1 : (u m).1 = i := congrArg Prod.fst hs
      have hu2 : (u m).2 = j := congrArg Prod.snd hs
      have hqm : ∀ w, q w i j = p w m := fun w => by
        rw [← hu1, ← hu2]
        exact hq_u w m
      by_cases hm : m ∈ activeRoot k
      · right
        simpa [hqm] using hp_bit m hm
      · left
        simp [hqm, hp_off _ m hm]
    · cases side
      · have he1 : (e b).1.1 = i := congrArg Prod.fst hs
        have he2 : (e b).1.2 = j := congrArg Prod.snd hs
        have hqb : ∀ w, q w i j = Y w (.inl b) := fun w => by
          rw [← he1, ← he2]
          exact (hq_e w b).1
        right
        simpa [hqb] using hmean (.inl b)
      · have he1 : (e b).2.1 = i := congrArg Prod.fst hs
        have he2 : (e b).2.2 = j := congrArg Prod.snd hs
        have hqb : ∀ w, q w i j = Y w (.inl b) := fun w => by
          rw [← he1, ← he2]
          exact (hq_e w b).2
        right
        simpa [hqb] using hmean (.inl b)
  have hq_diff (i : I) : (∑ w, if q w i 0 ≠ q w i 1 then μ w else 0) = 2 / 3 := by
    have h1 : ∀ w, (q w i 0 ≠ q w i 1) ↔ Y w (.inr (.inl i)) = true := fun w => hq_split w i
    simpa [h1] using hmean (.inr (.inl i))
  exact port_samples k μ (fun w b => Y w (.inl b)) hμ hsum p q hp_even hp_off hp_bit
    hq_u hq_e hq_even hq_diff
    (fun i => raw_pair_le μ hμ hsum (fun w => q w i) (hq_bit i) 0 2)
    (fun i => raw_pair_le μ hμ hsum (fun w => q w i) (hq_bit i) 0 3)

#print axioms port_samples
#print axioms split_samples

end
end CutParityLaw
