import MajorityMass
import TriangleLeg

/-!
# Odd leaf budget

For an even denominator, the parity of the three arm errors is the parity
obtained from the majority sides of the rooted internal splits.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The Boolean majority of one split, represented as a natural number. -/
def majorityBit (S : Finset V) (a b c : V) : ℕ :=
  if 2 ≤ hits S a b c then 1 else 0

/-- The rooted parity carried by one triple. -/
def oddCharge (r : V) (q : V → ℕ) (L : Multiset (Finset V))
    (a b c : V) : ℝ :=
  ((q r + (L.map fun S => majorityBit S a b c).sum) % 2 : ℕ)

omit [Fintype V] in
theorem majorityBit_cast (S : Finset V) (a b c : V) :
    (majorityBit S a b c : ℝ) = major S a b c := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    norm_num [majorityBit, major, hits, ha, hb, hc]

omit [Fintype V] in
private theorem split_perimeter (S : Finset V) (a b c : V) :
    across S a b + across S a c + across S b c =
      2 * (if hits S a b c = 1 ∨ hits S a b c = 2 then 1 else 0) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    norm_num [across, hits, ha, hb, hc]

omit [Fintype V] in
private theorem hits_split_majority (S : Finset V) (a b c : V) :
    (hits S a b c + (if hits S a b c = 1 ∨ hits S a b c = 2 then 1 else 0)) % 2 =
      majorityBit S a b c := by
  have hh : hits S a b c ≤ 3 := by
    unfold hits
    split_ifs <;> omega
  interval_cases h : hits S a b c <;> simp [h, majorityBit]

omit [Fintype V] in
private theorem hits_split_majority_eq (S : Finset V) (a b c : V) :
    ∃ t, (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) +
      (if c ∈ S then 1 else 0) +
      (if hits S a b c = 1 ∨ hits S a b c = 2 then 1 else 0) =
        2 * t + majorityBit S a b c := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S
    <;> simp [hits, majorityBit, ha, hb, hc]

omit [Fintype V] in
/-- Membership bits and majority bits have the same parity after split crossings are added. -/
theorem membership_majority_parity (L : Multiset (Finset V)) (a b c : V) :
    ((L.map fun S => if a ∈ S then 1 else 0).sum +
      (L.map fun S => if b ∈ S then 1 else 0).sum +
      (L.map fun S => if c ∈ S then 1 else 0).sum +
      (L.map fun S =>
        if hits S a b c = 1 ∨ hits S a b c = 2 then 1 else 0).sum) % 2 =
      (L.map fun S => majorityBit S a b c).sum % 2 := by
  have hex : ∃ t,
      (L.map fun S => if a ∈ S then 1 else 0).sum +
        (L.map fun S => if b ∈ S then 1 else 0).sum +
        (L.map fun S => if c ∈ S then 1 else 0).sum +
        (L.map fun S =>
          if hits S a b c = 1 ∨ hits S a b c = 2 then 1 else 0).sum =
        2 * t + (L.map fun S => majorityBit S a b c).sum := by
    induction L using Multiset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | cons S L ih =>
      obtain ⟨u, hu⟩ := hits_split_majority_eq S a b c
      obtain ⟨v, hv⟩ := ih
      refine ⟨u + v, ?_⟩
      simp only [Multiset.map_cons, Multiset.sum_cons]
      omega
  obtain ⟨t, ht⟩ := hex
  omega

omit [Fintype V] in
/-- A rooted split path determines each leaf parity. -/
theorem leaf_parity_eq_root (r : V) (q : V → ℕ) (L : Multiset (Finset V))
    (hr : ∀ S ∈ L, r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j)) (v : V) :
    q v % 2 =
      (q r + (L.map fun S => if v ∈ S then 1 else 0).sum) % 2 := by
  have hlen : lengthSum L v r =
      (L.map fun S => if v ∈ S then 1 else 0).sum := by
    unfold lengthSum
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro S hS
    simp [across, hr S hS]
  have hv := Nat.even_iff.mp (he v r)
  rw [hlen] at hv
  omega

omit [Fintype V] in
private theorem length_perimeter (L : Multiset (Finset V)) (a b c : V) :
    lengthSum L a b + lengthSum L a c + lengthSum L b c =
      2 * (L.map fun S =>
        if hits S a b c = 1 ∨ hits S a b c = 2 then 1 else 0).sum := by
  induction L using Multiset.induction_on with
  | empty => simp [lengthSum]
  | cons S L ih =>
    simp only [lengthSum_cons, Multiset.map_cons, Multiset.sum_cons]
    have hs := split_perimeter S a b c
    omega

omit [Fintype V] in
private theorem half_total_sum (L : Multiset (Finset V)) (q : V → ℕ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j)) (a b c : V) :
    (lengthSum L a b + q a + q b) / 2 +
        (lengthSum L a c + q a + q c) / 2 +
        (lengthSum L b c + q b + q c) / 2 =
      (L.map fun S =>
        if hits S a b c = 1 ∨ hits S a b c = 2 then 1 else 0).sum +
        q a + q b + q c := by
  obtain ⟨uab, hab⟩ := he a b
  obtain ⟨uac, hac⟩ := he a c
  obtain ⟨ubc, hbc⟩ := he b c
  have hp := length_perimeter L a b c
  omega

omit [Fintype V] [DecidableEq V] in
private theorem arm_error_even' {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ)
    (he : ∀ i j, Even (D i j + q i + q j)) (a b : V) :
    Even (armError k q D a b) := by
  have ht := arm_total hk q D a b (he a b)
  obtain ⟨m, hm⟩ := he a b
  have ht' : armError k q D a b + (D a b + q a + q b) =
      (k * armPrice k q D a b) + (k * armPrice k q D a b) := by
    calc
      _ = armError k q D a b + D a b + q a + q b := by omega
      _ = 2 * k * armPrice k q D a b := ht
      _ = _ := by ring
  have hmle : m ≤ k * armPrice k q D a b := by omega
  refine ⟨k * armPrice k q D a b - m, ?_⟩
  omega

omit [Fintype V] [DecidableEq V] in
private theorem half_error_parity {k : ℕ} (hk : 0 < k) (hke : Even k)
    (q : V → ℕ) (D : V → V → ℕ) (he : ∀ i j, Even (D i j + q i + q j))
    (a b : V) :
    (armError k q D a b / 2) % 2 = ((D a b + q a + q b) / 2) % 2 := by
  have ht := arm_total hk q D a b (he a b)
  obtain ⟨e, hee⟩ := he a b
  obtain ⟨u, hue⟩ := arm_error_even' hk q D he a b
  have ht' : armError k q D a b + (D a b + q a + q b) =
      (k * armPrice k q D a b) + (k * armPrice k q D a b) := by
    calc
      _ = armError k q D a b + D a b + q a + q b := by omega
      _ = 2 * k * armPrice k q D a b := ht
      _ = _ := by ring
  have hhalf : u + e = k * armPrice k q D a b := by
    omega
  have hs : Even (u + e) := by
    rw [hhalf]
    exact hke.mul_right _
  obtain ⟨z, hz⟩ := hs
  have hu : armError k q D a b / 2 = u := by omega
  have he' : (D a b + q a + q b) / 2 = e := by omega
  rw [hu, he']
  omega

omit [Fintype V] [DecidableEq V] in
private theorem triError_halves {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ) (he : ∀ i j, Even (D i j + q i + q j))
    (a b c : V) :
    triError k q D a b c =
      ((armError k q D a b / 2 : ℕ) : ℝ) +
        ((armError k q D a c / 2 : ℕ) : ℝ) +
        ((armError k q D b c / 2 : ℕ) : ℝ) := by
  obtain ⟨uab, hab⟩ := arm_error_even' hk q D he a b
  obtain ⟨uac, hac⟩ := arm_error_even' hk q D he a c
  obtain ⟨ubc, hbc⟩ := arm_error_even' hk q D he b c
  unfold triError
  rw [hab, hac, hbc]
  have hab' : (uab + uab) / 2 = uab := by omega
  have hac' : (uac + uac) / 2 = uac := by omega
  have hbc' : (ubc + ubc) / 2 = ubc := by omega
  rw [hab', hac', hbc']
  push_cast
  ring

omit [Fintype V] in
/-- The rooted parity is the parity of the three half arm errors. -/
theorem oddCharge_eq_errorParity {k : ℕ}
    (hk : 0 < k) (hke : Even k) (r : V) (q : V → ℕ)
    (L : Multiset (Finset V)) (hr : ∀ S ∈ L, r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j)) (a b c : V) :
    oddCharge r q L a b c =
      (((armError k q (lengthSum L) a b / 2 +
        armError k q (lengthSum L) a c / 2 +
        armError k q (lengthSum L) b c / 2) % 2 : ℕ) : ℝ) := by
  let eab := armError k q (lengthSum L) a b / 2
  let eac := armError k q (lengthSum L) a c / 2
  let ebc := armError k q (lengthSum L) b c / 2
  have hpab := half_error_parity hk hke q (lengthSum L) he a b
  have hpac := half_error_parity hk hke q (lengthSum L) he a c
  have hpbc := half_error_parity hk hke q (lengthSum L) he b c
  have hroot (v : V) :
      (q v + q r + (L.map fun S => if v ∈ S then 1 else 0).sum) % 2 = 0 := by
    have hlen : lengthSum L v r = (L.map fun S => if v ∈ S then 1 else 0).sum := by
      unfold lengthSum
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro S hS
      simp [across, hr S hS]
    have hv := Nat.even_iff.mp (he v r)
    rw [hlen] at hv
    omega
  have hper := length_perimeter L a b c
  have hhalf := half_total_sum L q he a b c
  have hmod : (eab + eac + ebc) % 2 =
      (q r + (L.map fun S => majorityBit S a b c).sum) % 2 := by
    dsimp only [eab, eac, ebc]
    have ha := hroot a
    have hb := hroot b
    have hc := hroot c
    have hbits := membership_majority_parity L a b c
    have hpab' := hpab
    have hpac' := hpac
    have hpbc' := hpbc
    omega
  rw [oddCharge, hmod]

omit [Fintype V] in
/-- The rooted parity is at most the triangle rounding error. -/
theorem oddCharge_le_triError {k : ℕ}
    (hk : 0 < k) (hke : Even k) (r : V) (q : V → ℕ)
    (L : Multiset (Finset V)) (hr : ∀ S ∈ L, r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j)) (a b c : V) :
    oddCharge r q L a b c ≤ triError k q (lengthSum L) a b c := by
  rw [oddCharge_eq_errorParity hk hke r q L hr he a b c]
  let eab := armError k q (lengthSum L) a b / 2
  let eac := armError k q (lengthSum L) a c / 2
  let ebc := armError k q (lengthSum L) b c / 2
  have hle : (eab + eac + ebc) % 2 ≤ eab + eac + ebc := Nat.mod_le _ _
  rw [triError_halves hk q (lengthSum L) he]
  exact_mod_cast hle

/-- The total rooted parity is at most the total triangle rounding error. -/
theorem weigh_oddCharge_le_triError {U : V → V → V → ℝ} (hu : TripleWeights U)
    {k : ℕ} (hk : 0 < k) (hke : Even k) (r : V) (q : V → ℕ)
    (L : Multiset (Finset V)) (hr : ∀ S ∈ L, r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j)) :
    weigh U (oddCharge r q L) ≤ weigh U (triError k q (lengthSum L)) :=
  weigh_le hu (oddCharge_le_triError hk hke r q L hr he)

/-- The majority payment differs from the side size by at most the cut spare. -/
theorem majority_deviation_le_spare {U : V → V → V → ℝ} (hu : TripleWeights U)
    (S : Finset V) (hs : large S) :
    |weigh U (fun a b c => (majorityBit S a b c : ℝ)) - (S.card : ℝ)| ≤
      spare U S := by
  have heq : (fun a b c => (majorityBit S a b c : ℝ)) = major S := by
    funext a b c
    exact majorityBit_cast S a b c
  rw [heq]
  change |payment U (major S) / 2 - (S.card : ℝ)| ≤ spare U S
  have hd := major_deviation hu S hs
  have hc := spare_cut hu S
  unfold slack at hd
  linarith

/-- The number of odd leaf weights, cast to the reals. -/
def leafOddMass (q : V → ℕ) : ℝ :=
  ∑ v, ((q v % 2 : ℕ) : ℝ)

/-- The number of oriented sides that contain one vertex. -/
def membershipPayment (K : Multiset (Finset V)) (v : V) : ℝ :=
  (K.map fun S => if v ∈ S then (1 : ℝ) else 0).sum

/-- The total oriented majority charge of one triple. -/
def majorityPayment (K : Multiset (Finset V)) (a b c : V) : ℝ :=
  (K.map fun S => (majorityBit S a b c : ℝ)).sum

/-- An orientation makes the leaf and triple parity sums equal to one constant. -/
def OrientedParity (r : V) (q : V → ℕ) (L K : Multiset (Finset V))
    (c : ℝ) : Prop :=
  (∀ v, ((q v % 2 : ℕ) : ℝ) + membershipPayment K v = c) ∧
    ∀ a b d, oddCharge r q L a b d + majorityPayment K a b d = c

/-- Remove each smaller shore before the larger shores that contain it. -/
inductive PeelLaminar : Multiset (Finset V) → Prop
  | empty : PeelLaminar 0
  | cons {A : Finset V} {L : Multiset (Finset V)}
      (head : ∀ S ∈ L, A ⊆ S ∨ Disjoint A S)
      (tail : PeelLaminar L) : PeelLaminar (A ::ₘ L)

omit [DecidableEq V] in
omit [Fintype V] in
theorem minimal_same_membership {A : Finset V} {L : Multiset (Finset V)}
    (hmin : ∀ S ∈ L, A ⊆ S ∨ Disjoint A S) {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    {S : Finset V} (hS : S ∈ L) : (u ∈ S ↔ v ∈ S) := by
  rcases hmin S hS with hAS | hdisj
  · simp [hAS hu, hAS hv]
  · have huS : u ∉ S := fun h => Finset.disjoint_left.mp hdisj hu h
    have hvS : v ∉ S := fun h => Finset.disjoint_left.mp hdisj hv h
    simp [huS, hvS]

omit [Fintype V] in
theorem minimal_length_zero {A : Finset V} {L : Multiset (Finset V)}
    (hmin : ∀ S ∈ L, A ⊆ S ∨ Disjoint A S) {u v : V} (hu : u ∈ A) (hv : v ∈ A) :
    lengthSum L u v = 0 := by
  unfold lengthSum
  apply Multiset.sum_eq_zero
  intro z hz
  obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hz
  have hsame := minimal_same_membership hmin hu hv hS
  by_cases huS : u ∈ S
  · have hvS : v ∈ S := hsame.mp huS
    simp [across, huS, hvS]
  · have hvS : v ∉ S := fun h => huS (hsame.mpr h)
    simp [across, huS, hvS]

omit [Fintype V] in
private theorem majority_sum_eq_member_of_same (L : Multiset (Finset V))
    {a b : V} (c : V) (hsame : ∀ S ∈ L, (a ∈ S ↔ b ∈ S)) :
    (L.map fun S => majorityBit S a b c).sum =
      (L.map fun S => if a ∈ S then 1 else 0).sum := by
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro S hS
  have hs := hsame S hS
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S
    <;> simp [majorityBit, hits, ha, hb, hc] at hs ⊢

omit [Fintype V] in
private theorem majorityBit_swap_right (S : Finset V) (a b c : V) :
    majorityBit S a b c = majorityBit S a c b := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S
    <;> simp [majorityBit, hits, ha, hb, hc]

omit [Fintype V] in
private theorem majorityBit_rotate (S : Finset V) (a b c : V) :
    majorityBit S a b c = majorityBit S b c a := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S
    <;> simp [majorityBit, hits, ha, hb, hc]

omit [Fintype V] in
theorem minimal_majority_member {A : Finset V} {L : Multiset (Finset V)}
    (hmin : ∀ S ∈ L, A ⊆ S ∨ Disjoint A S) (a b c : V)
    (hm : majorityBit A a b c = 1) :
    ∃ u, u ∈ A ∧ (L.map fun S => majorityBit S a b c).sum =
      (L.map fun S => if u ∈ S then 1 else 0).sum := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A
  · refine ⟨a, ha, majority_sum_eq_member_of_same L c
      (fun S hS => minimal_same_membership hmin ha hb hS)⟩
  · refine ⟨a, ha, majority_sum_eq_member_of_same L c
      (fun S hS => minimal_same_membership hmin ha hb hS)⟩
  · refine ⟨a, ha, ?_⟩
    rw [show (L.map fun S => majorityBit S a b c).sum =
        (L.map fun S => majorityBit S a c b).sum by
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro S _
      exact majorityBit_swap_right S a b c]
    exact majority_sum_eq_member_of_same L b
      (fun S hS => minimal_same_membership hmin ha hc hS)
  · simp [majorityBit, hits, ha, hb, hc] at hm
  · refine ⟨b, hb, ?_⟩
    rw [show (L.map fun S => majorityBit S a b c).sum =
        (L.map fun S => majorityBit S b c a).sum by
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro S _
      exact majorityBit_rotate S a b c]
    exact majority_sum_eq_member_of_same L a
      (fun S hS => minimal_same_membership hmin hb hc hS)
  · simp [majorityBit, hits, ha, hb, hc] at hm
  · simp [majorityBit, hits, ha, hb, hc] at hm
  · simp [majorityBit, hits, ha, hb, hc] at hm

private theorem membershipPayment_sum (K : Multiset (Finset V)) :
    (∑ v, membershipPayment K v) = (K.map fun S => (S.card : ℝ)).sum := by
  induction K using Multiset.induction_on with
  | empty => simp [membershipPayment]
  | cons S K ih =>
    simp only [membershipPayment, Multiset.map_cons, Multiset.sum_cons]
    rw [sum_add_distrib]
    change (∑ x, if x ∈ S then 1 else 0) + (∑ v, membershipPayment K v) = _
    rw [ih]
    simp

private theorem majorityPayment_weigh {U : V → V → V → ℝ}
    (K : Multiset (Finset V)) :
    weigh U (majorityPayment K) =
      (K.map fun S => weigh U (fun a b c => (majorityBit S a b c : ℝ))).sum := by
  induction K using Multiset.induction_on with
  | empty =>
    change weigh U 0 = 0
    exact map_zero (weigh U)
  | cons S K ih =>
    rw [show majorityPayment (S ::ₘ K) =
        (fun a b c => (majorityBit S a b c : ℝ)) + majorityPayment K by
      funext a b c
      simp [majorityPayment]]
    rw [map_add, ih, Multiset.map_cons, Multiset.sum_cons]

omit [DecidableEq V] in
private theorem weigh_const {U : V → V → V → ℝ} (hu : TripleWeights U) (c : ℝ) :
    weigh U (fun _ _ _ => c) = c * Fintype.card V := by
  have hone : weigh U (fun _ _ _ => (1 : ℝ)) = Fintype.card V := by
    change payment U (fun _ _ _ => 1) / 2 = Fintype.card V
    linarith [payment_one hu]
  rw [show (fun _ _ _ => c) = c • (fun _ _ _ => (1 : ℝ)) by
    funext a b d
    simp]
  rw [map_smul]
  simp [hone]

/-- An oriented parity certificate gives the signed majority identity. -/
theorem oriented_parity_identity {U : V → V → V → ℝ} (hu : TripleWeights U)
    (r : V) (q : V → ℕ) (L K : Multiset (Finset V)) (c : ℝ)
    (ho : OrientedParity r q L K c) :
    leafOddMass q = weigh U (oddCharge r q L) +
      (K.map fun S =>
        weigh U (fun a b d => (majorityBit S a b d : ℝ)) - (S.card : ℝ)).sum := by
  have hv : leafOddMass q + (∑ v, membershipPayment K v) =
      ∑ _v : V, c := by
    unfold leafOddMass
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => ho.1 v
  rw [membershipPayment_sum] at hv
  have ht : weigh U (oddCharge r q L) + weigh U (majorityPayment K) =
      weigh U (fun _ _ _ => c) := by
    rw [← map_add]
    apply congrArg (weigh U)
    funext a b d
    exact ho.2 a b d
  rw [majorityPayment_weigh, weigh_const hu] at ht
  simp only [sum_const, card_univ, nsmul_eq_mul] at hv
  rw [Multiset.sum_map_sub]
  linarith

/-- An oriented parity certificate bounds all odd leaves by error plus cut spare. -/
theorem oriented_odd_budget {U : V → V → V → ℝ} (hu : TripleWeights U)
    {k : ℕ} (hk : 0 < k) (hke : Even k) (r : V) (q : V → ℕ)
    (L K : Multiset (Finset V)) (c : ℝ)
    (hr : ∀ S ∈ L, r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (ho : OrientedParity r q L K c) (hK : ∀ S ∈ K, large S)
    (hcard : K.card = L.card)
    (hlen : ∀ i j, lengthSum K i j = lengthSum L i j) :
    leafOddMass q ≤ weigh U (triError k q (lengthSum L)) + totalSpare U L := by
  have hid := oriented_parity_identity hu r q L K c ho
  have hdev :
      (K.map fun S =>
        weigh U (fun a b d => (majorityBit S a b d : ℝ)) - (S.card : ℝ)).sum ≤
        totalSpare U K := by
    unfold totalSpare
    apply Multiset.sum_map_le_sum_map
    intro S hSK
    have hd := majority_deviation_le_spare hu S (hK S hSK)
    exact (le_abs_self _).trans hd
  have hspare : totalSpare U K = totalSpare U L := by
    have h1 := totalSpare_price hu K
    have h2 := totalSpare_price hu L
    simp_rw [hcard, hlen] at h1
    linarith
  have herr := weigh_oddCharge_le_triError hu hk hke r q L hr he
  rw [hspare] at hdev
  linarith


omit [Fintype V] in
/-- The triangle error is an integer with the parity of the majority charge. -/
theorem oddCharge_gap {k : ℕ} (hk : 0 < k) (hke : Even k)
    (r : V) (q : V → ℕ) (L : Multiset (Finset V)) (hr : ∀ S ∈ L, r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j)) (a b c : V)
    (ht : 2 ≤ triError k q (lengthSum L) a b c) :
    oddCharge r q L a b c + 2 ≤ triError k q (lengthSum L) a b c := by
  rw [oddCharge_eq_errorParity hk hke r q L hr he]
  rw [triError_halves hk q (lengthSum L) he] at ht ⊢
  norm_cast at ht ⊢
  omega

#print axioms oddCharge_gap
#print axioms leaf_parity_eq_root
#print axioms membership_majority_parity
#print axioms oddCharge_eq_errorParity
#print axioms oddCharge_le_triError
#print axioms weigh_oddCharge_le_triError
#print axioms majority_deviation_le_spare
#print axioms minimal_same_membership
#print axioms minimal_length_zero
#print axioms minimal_majority_member
#print axioms oriented_parity_identity
#print axioms oriented_odd_budget
end
end HalfCuts
