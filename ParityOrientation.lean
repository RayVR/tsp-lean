import OddBudget

/-!
# Parity orientations of rooted laminar splits

The removal sequence determines the direction of each split. The orientation makes
the leaf parity and the triple-majority parity equal to one constant.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem majority_compl_bit (A : Finset V) (a b c : V) :
    majorityBit Aᶜ a b c + majorityBit A a b c = 1 := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A
    <;> simp [majorityBit, hits, ha, hb, hc]

/-- A rooted removal sequence gives one orientation for leaf and triple parity. -/
theorem exists_oriented_parity (r : V) (q : V → ℕ) (L : Multiset (Finset V))
    (hlam : PeelLaminar L) (hr : ∀ S ∈ L, r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hlarge : ∀ S ∈ L, large S) :
    ∃ K c, K.card = L.card ∧ (∀ S ∈ K, large S) ∧
      (∀ i j, lengthSum K i j = lengthSum L i j) ∧ OrientedParity r q L K c := by
  induction hlam generalizing q with
  | empty =>
    refine ⟨0, ((q r % 2 : ℕ) : ℝ), by simp, by simp, ?_, ?_⟩
    · intro i j
      simp [lengthSum]
    · constructor
      · intro v
        have hv := Nat.even_iff.mp (he v r)
        simp [lengthSum] at hv
        simp only [membershipPayment, Multiset.map_zero, Multiset.sum_zero, add_zero]
        congr 1
        omega
      · intro a b c
        simp [oddCharge, majorityPayment]
  | @cons A L hmin htail ih =>
    let q' : V → ℕ := fun v => q v + if v ∈ A then 1 else 0
    have hrA : r ∉ A := hr A (by simp)
    have hrL : ∀ S ∈ L, r ∉ S := fun S hS => hr S (by simp [hS])
    have he' : ∀ i j, Even (lengthSum L i j + q' i + q' j) := by
      intro i j
      have h := Nat.even_iff.mp (he i j)
      rw [Nat.even_iff]
      simp only [lengthSum_cons] at h
      dsimp only [q']
      by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
        <;> simp [across, hi, hj] at h ⊢ <;> omega
    have hlargeL : ∀ S ∈ L, large S := fun S hS => hlarge S (by simp [hS])
    obtain ⟨K, c, hcard, hlargeK, hlen, ho⟩ := ih q' hrL he' hlargeL
    have hAn : A.Nonempty := by
      apply Finset.card_pos.mp
      have hA := (hlarge A (by simp)).1
      omega
    obtain ⟨z, hzA⟩ := hAn
    let d : ℕ := q' z % 2
    have hdlt : d < 2 := Nat.mod_lt _ (by decide)
    have hpar (v : V) (hvA : v ∈ A) : q' v % 2 = d := by
      have hz := Nat.even_iff.mp (he' v z)
      rw [minimal_length_zero hmin hvA hzA] at hz
      dsimp only [d]
      omega
    let T : Finset V := if d = 0 then Aᶜ else A
    let K' : Multiset (Finset V) := T ::ₘ K
    let c' : ℝ := if d = 0 then c + 1 else c
    refine ⟨K', c', ?_, ?_, ?_, ?_⟩
    · simp [K', hcard]
    · intro S hS
      simp only [K', Multiset.mem_cons] at hS
      rcases hS with rfl | hSK
      · by_cases hd : d = 0
        · have hA := hlarge A (by simp)
          simp [T, hd, large, hA.1, hA.2]
        · simpa [T, hd] using hlarge A (by simp)
      · exact hlargeK S hSK
    · intro i j
      simp only [K', lengthSum_cons, hlen]
      by_cases hd : d = 0
      · simp [T, hd, across_compl]
      · simp [T, hd]
    · constructor
      · intro v
        have hov := ho.1 v
        by_cases hd : d = 0
        · by_cases hvA : v ∈ A
          · have hp := hpar v hvA
            have hqp : q' v % 2 = 0 := hp.trans hd
            have hqv : q v % 2 = 1 := by
              have hmod := Nat.mod_lt (q v) (by decide : 0 < 2)
              dsimp only [q'] at hp
              simp [hvA, hd] at hp
              omega
            rw [hqp] at hov
            simp [K', T, c', hd, membershipPayment, hvA, hqv] at hov ⊢
            linarith
          · have hqv : q' v = q v := by simp [q', hvA]
            simp [K', T, c', hd, membershipPayment, hvA, hqv] at hov ⊢
            linarith
        · have hd1 : d = 1 := by omega
          by_cases hvA : v ∈ A
          · have hp := hpar v hvA
            have hqp : q' v % 2 = 1 := hp.trans hd1
            have hqv : q v % 2 = 0 := by
              have hmod := Nat.mod_lt (q v) (by decide : 0 < 2)
              dsimp only [q'] at hp
              simp [hvA, hd1] at hp
              omega
            rw [hqp] at hov
            simp [K', T, c', hd, membershipPayment, hvA, hqv] at hov ⊢
            linarith
          · have hqv : q' v = q v := by simp [q', hvA]
            simp [K', T, c', hd, membershipPayment, hvA, hqv] at hov ⊢
            linarith
      · intro a b x
        have hot := ho.2 a b x
        let m := majorityBit A a b x
        have hmle : m ≤ 1 := by
          dsimp only [m, majorityBit]
          split_ifs <;> omega
        have hrootq : q' r = q r := by simp [q', hrA]
        have hcharge0 (hm : m = 0) :
            oddCharge r q (A ::ₘ L) a b x = oddCharge r q' L a b x := by
          unfold oddCharge
          simp only [Multiset.map_cons, Multiset.sum_cons]
          rw [show majorityBit A a b x = m by rfl, hm, zero_add, hrootq]
        have hcharge1 (hm : m = 1) :
            oddCharge r q (A ::ₘ L) a b x + oddCharge r q' L a b x = 1 := by
          unfold oddCharge
          simp only [Multiset.map_cons, Multiset.sum_cons]
          rw [show majorityBit A a b x = m by rfl, hm, hrootq]
          have h1 := Nat.mod_lt (q r + 1 +
            (L.map fun S => majorityBit S a b x).sum) (by decide : 0 < 2)
          have h2 := Nat.mod_lt (q r +
            (L.map fun S => majorityBit S a b x).sum) (by decide : 0 < 2)
          have hnat : (q r + (1 +
              (L.map fun S => majorityBit S a b x).sum)) % 2 +
              (q r + (L.map fun S => majorityBit S a b x).sum) % 2 = 1 := by
            omega
          exact_mod_cast hnat
        have htail (hm : m = 1) : oddCharge r q' L a b x = (d : ℝ) := by
          obtain ⟨u, huA, hsum⟩ := minimal_majority_member hmin a b x hm
          have hu := leaf_parity_eq_root r q' L hrL he' u
          have hp := hpar u huA
          unfold oddCharge
          rw [hsum]
          exact_mod_cast (hu.symm.trans hp)
        have hcomp : majorityBit Aᶜ a b x + m = 1 := by
          dsimp only [m]
          exact majority_compl_bit A a b x
        by_cases hd : d = 0
        · by_cases hm : m = 0
          · have hc0 := hcharge0 hm
            have hmc : majorityBit Aᶜ a b x = 1 := by omega
            simp [K', T, c', hd, majorityPayment, hmc] at hot ⊢
            linarith
          · have hm1 : m = 1 := by omega
            have hc1 := hcharge1 hm1
            have ht0 := htail hm1
            simp [hd] at ht0
            have hmc : majorityBit Aᶜ a b x = 0 := by omega
            simp [K', T, c', hd, majorityPayment, hmc] at hot ⊢
            linarith
        · have hd1 : d = 1 := by omega
          by_cases hm : m = 0
          · have hc0 := hcharge0 hm
            have hma : majorityBit A a b x = 0 := by simpa [m] using hm
            simp [K', T, c', hd, majorityPayment, hma] at hot ⊢
            linarith
          · have hm1 : m = 1 := by omega
            have hc1 := hcharge1 hm1
            have ht1 := htail hm1
            simp [hd1] at ht1
            have hma : majorityBit A a b x = 1 := by simpa [m] using hm1
            simp [K', T, c', hd, majorityPayment, hma] at hot ⊢
            linarith

#print axioms exists_oriented_parity
end
end HalfCuts
