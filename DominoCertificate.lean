import DominoPrice
import FiberTurns

namespace Domino

open Finset FractionalCuts CutObjectives

private def partitionCount {V J : Type} {K : J → Type}
    [∀ i, DecidableEq (K i)] (s : Finset J) (P : (i : J) → V → K i)
    (u v : V) : ℕ :=
  ∑ i ∈ s, step (P i) u v

private def rainbowB {A : Type} [DecidableEq A] (a b c : A) : Bool :=
  decide (a ≠ b) && (decide (a ≠ c) && decide (b ≠ c))

private theorem delta_complement {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (a b : V) : delta Sᶜ a b = delta S a b := by
  unfold delta
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]

private theorem step_triangle_mod {A : Type} [DecidableEq A] (a b c : A) :
    (step (fun x : Fin 3 => if x = 0 then a else if x = 1 then b else c) 0 1 +
      step (fun x : Fin 3 => if x = 0 then a else if x = 1 then b else c) 0 2 +
      step (fun x : Fin 3 => if x = 0 then a else if x = 1 then b else c) 1 2) % 2 =
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0 := by
  unfold step
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c <;> simp [hac]
  · by_cases hac : a = c
    · subst c
      simp [hab, Ne.symm hab]
    · by_cases hbc : b = c
      · subst c
        simp [hab, hac, Ne.symm hab]
      · simp [hab, hac, hbc]

private theorem count_triangle_mod {V J : Type} {K : J → Type}
    [∀ i, DecidableEq (K i)] [DecidableEq J]
    (s : Finset J) (P : (i : J) → V → K i) (u v w : V) :
    (partitionCount s P u v + partitionCount s P u w + partitionCount s P v w) % 2 =
      (s.filter fun i => rainbowB (P i u) (P i v) (P i w) = true).card % 2 := by
  induction s using Finset.induction_on with
  | empty => simp [partitionCount]
  | @insert i s hi ih =>
      have hstep := step_triangle_mod (P i u) (P i v) (P i w)
      have hterm :
          (step (P i) u v + step (P i) u w + step (P i) v w) % 2 =
            if rainbowB (P i u) (P i v) (P i w) = true then 1 else 0 := by
        simpa [step, rainbowB] using hstep
      have htotal :
          partitionCount (insert i s) P u v + partitionCount (insert i s) P u w +
              partitionCount (insert i s) P v w =
            (step (P i) u v + step (P i) u w + step (P i) v w) +
              (partitionCount s P u v + partitionCount s P u w + partitionCount s P v w) := by
        simp [partitionCount, hi]
        omega
      rw [htotal, Nat.add_mod, hterm, ih]
      by_cases hr : rainbowB (P i u) (P i v) (P i w) = true
      · have hif : i ∉ s.filter fun j => rainbowB (P j u) (P j v) (P j w) = true := by
          intro him
          exact hi (mem_filter.mp him).1
        simp [filter_insert, hr, hif, Nat.add_mod, Nat.add_comm]
      · simp [filter_insert, hr, Nat.add_mod]

private theorem complement_partition_delta_sum {V J : Type} [Fintype V] [DecidableEq V]
    {K : J → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] [DecidableEq J]
    (s : Finset J) (P : (i : J) → V → K i) (a b : V) :
    (∑ q : Sigma fun i : ↥s => K i.val,
      delta (((univ.filter fun v => P q.1.val v = q.2) : Finset V)ᶜ) a b) =
        2 * (partitionCount s P a b : ℝ) := by
  rw [Fintype.sum_sigma]
  calc
    (∑ i : ↥s, ∑ j : K i.val,
        delta (((univ.filter fun v => P i.val v = j) : Finset V)ᶜ) a b) =
        ∑ i : ↥s, if P i.val a = P i.val b then 0 else 2 := by
      apply sum_congr rfl
      intro i _
      calc
        (∑ j : K i.val,
            delta (((univ.filter fun v => P i.val v = j) : Finset V)ᶜ) a b) =
            ∑ j : K i.val, delta (univ.filter fun v => P i.val v = j) a b := by
              apply sum_congr rfl
              intro j _
              exact delta_complement (univ.filter fun v => P i.val v = j) a b
        _ = if P i.val a = P i.val b then 0 else 2 := fiber_delta_sum (P i.val) a b
    _ = ∑ i ∈ s, (if P i a = P i b then 0 else 2) := by
      rw [sum_subtype s (fun _ => Iff.rfl)]
    _ = 2 * (partitionCount s P a b : ℝ) := by
      unfold partitionCount step
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      split <;> norm_num

private theorem complement_partition_sign_sum {V J : Type} [Fintype V] [DecidableEq V]
    {K : J → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] [DecidableEq J]
    (s : Finset J) (P : (i : J) → V → K i) (v a b : V) :
    (∑ q : Sigma fun i : ↥s => K i.val,
      signTurn (((univ.filter fun x => P q.1.val x = q.2) : Finset V)ᶜ) v a b) =
        (s.filter fun i => rainbowB (P i v) (P i a) (P i b) = true).card := by
  rw [Fintype.sum_sigma]
  calc
    (∑ i : ↥s, ∑ j : K i.val,
        signTurn (((univ.filter fun x => P i.val x = j) : Finset V)ᶜ) v a b) =
        ∑ i : ↥s, if rainbowB (P i.val v) (P i.val a) (P i.val b) = true then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      calc
        (∑ j : K i.val,
            signTurn (((univ.filter fun x => P i.val x = j) : Finset V)ᶜ) v a b) =
            -(∑ j : K i.val, signTurn (univ.filter fun x => P i.val x = j) v a b) := by
              simp_rw [signTurn_complement]
              rw [sum_neg_distrib]
        _ = -(if P i.val v ≠ P i.val a ∧ P i.val v ≠ P i.val b ∧
              P i.val a ≠ P i.val b then -1 else 0) := by
              rw [fiber_sign_sum]
        _ = if rainbowB (P i.val v) (P i.val a) (P i.val b) = true then 1 else 0 := by
              by_cases hr : P i.val v ≠ P i.val a ∧ P i.val v ≠ P i.val b ∧
                P i.val a ≠ P i.val b <;> norm_num [rainbowB, hr]
    _ = ∑ i ∈ s, if rainbowB (P i v) (P i a) (P i b) = true then 1 else 0 := by
      rw [sum_subtype s (fun _ => Iff.rfl)]
    _ = (s.filter fun i => rainbowB (P i v) (P i a) (P i b) = true).card := by
      rw [sum_boole]

private theorem partition_certificate_aux {V J : Type} [Fintype V] [DecidableEq V]
    {K : J → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (s : Finset J) (P : (i : J) → V → K i) (H : V → ℕ)
    (hs : ∀ i ∈ s, Function.Surjective (P i))
    (hn : ∀ i ∈ s, 3 ≤ Fintype.card (K i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u v w,
      (P i u ≠ P i v ∧ P i u ≠ P i w ∧ P i v ≠ P i w) →
        ¬(P j u ≠ P j v ∧ P j u ≠ P j w ∧ P j v ≠ P j w)) :
    ∃ (I : Type) (_ : Fintype I) (A : I → Finset V) (w : I → ℝ),
      OrientedBound A w
        (fun u v => ((partitionCount s P u v + H u + H v) % 2 : ℕ))
        (fun u v => ((partitionCount s P u v +
          (partitionCount s P u v + H u + H v) % 2 : ℕ) : ℝ)) ∧
      (∑ i, w i) = ((∑ i ∈ s, Fintype.card (K i) : ℕ) : ℝ) := by
  classical
  let I := Sigma fun i : ↥s => K i.val
  let A : I → Finset V := fun q =>
    ((univ.filter fun v => P q.1.val v = q.2) : Finset V)ᶜ
  let w : I → ℝ := fun _ => 1
  refine ⟨I, inferInstance, A, w, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q
      rcases q with ⟨i, j⟩
      change LargeSide (((univ.filter fun v => P i.val v = j) : Finset V)ᶜ)
      obtain ⟨g, hg⟩ := (hs i.val i.property).hasRightInverse
      have hTcard : (((({j} : Finset (K i.val))ᶜ).image g).card) =
          Fintype.card (K i.val) - 1 := by
        rw [card_image_of_injective _ hg.injective, card_compl]
        simp
      have hsub : ((({j} : Finset (K i.val))ᶜ).image g) ⊆
          ((univ.filter fun v => P i.val v = j) : Finset V)ᶜ := by
        intro x hx
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
        simp only [mem_compl, mem_filter, mem_univ, true_and]
        intro hqj
        have heq : q = j := by rw [← hg q, hqj]
        apply (mem_compl.mp hq)
        simp [heq]
      constructor
      · have hcard := card_le_card hsub
        have hthree := hn i.val i.property
        omega
      · intro hEq
        have hx : g j ∈ ((univ.filter fun v => P i.val v = j) : Finset V)ᶜ := by
          rw [hEq]
          exact mem_univ _
        simp only [mem_compl, mem_filter, mem_univ, true_and] at hx
        exact hx (hg j)
    · intro q
      norm_num [w]
    · intro a b
      positivity
    · intro a b
      have hdelta := complement_partition_delta_sum s P a b
      dsimp [A, w]
      simp only [one_mul]
      rw [hdelta]
      push_cast
      ring
    · intro v a b hab
      have hsign := complement_partition_sign_sum s P v a b
      dsimp [A, w]
      simp only [one_mul]
      rw [hsign]
      let R := s.filter fun i => rainbowB (P i v) (P i a) (P i b) = true
      have hRle : R.card ≤ 1 := by
        rw [card_le_one]
        intro i hi j hj
        have hiS : i ∈ s := (mem_filter.mp hi).1
        have hjS : j ∈ s := (mem_filter.mp hj).1
        have hir : P i v ≠ P i a ∧ P i v ≠ P i b ∧ P i a ≠ P i b := by
          simpa [R, rainbowB] using (mem_filter.mp hi).2
        have hjr : P j v ≠ P j a ∧ P j v ≠ P j b ∧ P j a ≠ P j b := by
          simpa [R, rainbowB] using (mem_filter.mp hj).2
        by_cases hne : i = j
        · exact hne
        · exfalso
          exact (hd i hiS j hjS hne v a b hir) hjr
      change (R.card : ℝ) ≤
        ((partitionCount s P v a + H v + H a) % 2 : ℕ) +
          ((partitionCount s P v b + H v + H b) % 2 : ℕ) +
          ((partitionCount s P a b + H a + H b) % 2 : ℕ)
      by_cases hRzero : R.card = 0
      · rw [hRzero]
        norm_num
        positivity
      · have hRone : R.card = 1 := by omega
        have hmod := count_triangle_mod s P v a b
        change (partitionCount s P v a + partitionCount s P v b + partitionCount s P a b) % 2 =
          R.card % 2 at hmod
        rw [hRone] at hmod
        norm_num at hmod
        have hextra : 1 ≤
            (partitionCount s P v a + H v + H a) % 2 +
              (partitionCount s P v b + H v + H b) % 2 +
              (partitionCount s P a b + H a + H b) % 2 := by
          omega
        rw [hRone]
        exact_mod_cast hextra
  · simp only [w, sum_const, card_univ, nsmul_eq_mul, one_mul]
    rw [Fintype.card_sigma]
    have hnat : (∑ i : ↥s, Fintype.card (K i.val)) =
        ∑ i ∈ s, Fintype.card (K i) := by
      exact (sum_subtype s (fun _ => Iff.rfl) (fun i => Fintype.card (K i))).symm
    rw [hnat]
    push_cast
    ring

theorem partition_certificate {V J : Type} [Fintype V] [DecidableEq V]
    {K : J → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (s : Finset J) (P : (i : J) → V → K i) (H : V → ℕ)
    (hs : ∀ i ∈ s, Function.Surjective (P i))
    (hn : ∀ i ∈ s, 3 ≤ Fintype.card (K i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u v w,
      (P i u ≠ P i v ∧ P i u ≠ P i w ∧ P i v ≠ P i w) →
        ¬(P j u ≠ P j v ∧ P j u ≠ P j w ∧ P j v ≠ P j w)) :
    let D := fun u v => ∑ i ∈ s, step (P i) u v
    ∃ (I : Type) (_ : Fintype I) (A : I → Finset V) (w : I → ℝ) (R : V → V → ℝ),
      OrientedBound A w R
        (fun u v => ((D u v + (D u v + H u + H v) % 2 : ℕ) : ℝ)) ∧
      (∑ i, w i) = ((∑ i ∈ s, Fintype.card (K i) : ℕ) : ℝ) := by
  dsimp only
  rcases partition_certificate_aux s P H hs hn hd with ⟨I, hI, A, w, hbound, hsum⟩
  exact ⟨I, hI, A, w,
    (fun u v => ((partitionCount s P u v + H u + H v) % 2 : ℕ)), hbound, hsum⟩

theorem certificate {V J : Type} [Fintype V] [DecidableEq V]
    (s : Finset J) (P : J → V → Fin 3) (H : V → ℕ)
    (hs : ∀ i ∈ s, Function.Surjective (P i)) (hd : Separate s P) :
    ∃ (I : Type) (_ : Fintype I) (A : I → Finset V) (w : I → ℝ),
      OrientedBound A w (extra s P H) (price s P H) ∧
        (∑ i, w i) = 3 * (s.card : ℝ) := by
  classical
  have hn : ∀ i ∈ s, 3 ≤ Fintype.card (Fin 3) := by simp
  have hd' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u v w,
      (P i u ≠ P i v ∧ P i u ≠ P i w ∧ P i v ≠ P i w) →
        ¬(P j u ≠ P j v ∧ P j u ≠ P j w ∧ P j v ≠ P j w) := by
    intro i hi j hj hij u v w hir
    exact hd i hi j hj hij u v w hir
  rcases partition_certificate_aux (K := fun _ => Fin 3) s P H hs hn hd' with
    ⟨I, hI, A, w, hbound, hsum⟩
  refine ⟨I, hI, A, w, ?_, ?_⟩
  · change OrientedBound A w (extra s P H)
      (fun u v => ((count s P u v + (count s P u v + H u + H v) % 2 : ℕ) : ℝ)) at hbound
    rw [show (fun u v => ((count s P u v + (count s P u v + H u + H v) % 2 : ℕ) : ℝ)) =
        price s P H by
      funext u v
      simp [price, extra]] at hbound
    exact hbound
  · rw [hsum]
    simp
    ring

#print axioms partition_certificate
#print axioms certificate

end Domino
