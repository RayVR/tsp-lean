import ReducedTrees

namespace HalfCuts

/-- The residue is the shorter distance to a multiple of `k`. -/
def residue (k n : ℕ) : ℕ := min (n % k) (k - n % k)

/-- The arm price is the ceiling of the total length divided by 2k. -/
def armPrice {V : Type} (k : ℕ) (q : V → ℕ) (D : V → V → ℕ)
    (a b : V) : ℕ := ((D a b + q a + q b) / 2) ⌈/⌉ k

/-- The arm error is the difference between 2k times the price and the length. -/
def armError {V : Type} (k : ℕ) (q : V → ℕ) (D : V → V → ℕ)
    (a b : V) : ℕ := 2 * k * armPrice k q D a b - (D a b + q a + q b)

theorem arm_total {V : Type} {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ) (a b : V)
    (he : Even (D a b + q a + q b)) :
    armError k q D a b + D a b + q a + q b = 2 * k * armPrice k q D a b := by
  obtain ⟨d,hd⟩ := he
  have hprice : armPrice k q D a b = d ⌈/⌉ k := by
    simp [armPrice,hd,← two_mul]
  have hle : d ≤ k * (d ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hk).mp le_rfl
  unfold armError
  rw [hprice,mul_assoc]
  omega

theorem arm_residue {V : Type} {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ)
    (hsymm : ∀ a b, D a b = D b a) (hzero : ∀ a, D a a = 0)
    (htriangle : ∀ a b c, D a c ≤ D a b + D b c)
    (heven : ∀ a b, a ≠ b → Even (D a b + q a + q b))
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    2 * residue k (q a) + D b c ≤
      armError k q D a b + armError k q D a c + armError k q D b c +
        D a b + D a c := by
  let A := (D a b + q a + q b) / 2
  let B := (D a c + q a + q c) / 2
  let C := (D b c + q b + q c) / 2
  let pA := A ⌈/⌉ k
  let pB := B ⌈/⌉ k
  let pC := C ⌈/⌉ k
  let t := q a / k
  let s := q a % k
  obtain ⟨dA, hdA⟩ := heven a b hab
  obtain ⟨dB, hdB⟩ := heven a c hac
  obtain ⟨dC, hdC⟩ := heven b c hbc
  have hA : D a b + q a + q b = 2 * A := by
    dsimp [A]
    rw [hdA]
    omega
  have hB : D a c + q a + q c = 2 * B := by
    dsimp [B]
    rw [hdB]
    omega
  have hC : D b c + q b + q c = 2 * C := by
    dsimp [C]
    rw [hdC]
    omega
  have hqa : q a = k * t + s := by
    simpa [t, s, Nat.mul_comm] using (Nat.div_add_mod (q a) k).symm
  have hs : s < k := by
    dsimp [s]
    exact Nat.mod_lt _ hk
  have hr1 : residue k (q a) ≤ s := by
    simp [residue, s]
  have hr2 : residue k (q a) ≤ k - s := by
    simp [residue, s]
  have hpA : A ≤ k * pA := (ceilDiv_le_iff_le_mul hk).1 le_rfl
  have hpB : B ≤ k * pB := (ceilDiv_le_iff_le_mul hk).1 le_rfl
  have hpC : C ≤ k * pC := (ceilDiv_le_iff_le_mul hk).1 le_rfl
  have hABC : C + q a ≤ A + B := by
    have hD := htriangle b a c
    rw [hsymm b a] at hD
    have hD' : D b c + D a a ≤ D a b + D a c := by
      rw [hzero a]
      exact hD
    rw [hzero a] at hD'
    omega
  have hp : pC + t ≤ pA + pB := by
    rw [← ceilDiv_add_mul C t k hk]
    apply (ceilDiv_le_iff_le_mul hk).2
    rw [Nat.mul_add]
    omega
  have hEA : armError k q D a b = 2 * (k * pA - A) := by
    unfold armError armPrice
    change 2 * k * pA - (D a b + q a + q b) = _
    rw [hA, Nat.mul_sub_left_distrib]
    simp [Nat.mul_assoc]
  have hEB : armError k q D a c = 2 * (k * pB - B) := by
    unfold armError armPrice
    change 2 * k * pB - (D a c + q a + q c) = _
    rw [hB, Nat.mul_sub_left_distrib]
    simp [Nat.mul_assoc]
  have hEC : armError k q D b c = 2 * (k * pC - C) := by
    unfold armError armPrice
    change 2 * k * pC - (D b c + q b + q c) = _
    rw [hC, Nat.mul_sub_left_distrib]
    simp [Nat.mul_assoc]
  by_cases hbig : pC + t < pA + pB
  · have hmul : k * (pC + t + 1) ≤ k * (pA + pB) := by
      exact Nat.mul_le_mul_left k (by omega)
    have hmul' : k * pC + k * t + k ≤ k * pA + k * pB := by
      simpa [Nat.mul_add, Nat.add_assoc] using hmul
    omega
  · have heq : pA + pB = pC + t := by omega
    have hsum : A + B ≤ k * pA + k * pB := Nat.add_le_add hpA hpB
    have heq' : k * pA + k * pB = k * pC + k * t := by
      simpa [Nat.mul_add] using congrArg (k * ·) heq
    have hgap : s ≤ k * pC - C := by
      omega
    omega

theorem triple_residue {V : Type} {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ)
    (hsymm : ∀ a b, D a b = D b a) (hzero : ∀ a, D a a = 0)
    (htriangle : ∀ a b c, D a c ≤ D a b + D b c)
    (heven : ∀ a b, a ≠ b → Even (D a b + q a + q b))
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    2 * (residue k (q a) + residue k (q b) + residue k (q c)) ≤
      3 * (armError k q D a b + armError k q D a c + armError k q D b c) +
        D a b + D a c + D b c := by
  have ha := arm_residue hk q D hsymm hzero htriangle heven hab hac hbc
  have hb := arm_residue hk q D hsymm hzero htriangle heven
    hab.symm hbc hac
  have hc := arm_residue hk q D hsymm hzero htriangle heven
    hac.symm hbc.symm hab
  have herr (u v : V) : armError k q D u v = armError k q D v u := by
    have hsum : D u v + q u + q v = D v u + q v + q u := by
      rw [hsymm u v]
      omega
    unfold armError armPrice
    rw [hsum]
  rw [herr b a] at hb
  rw [herr c a, herr c b] at hc
  rw [hsymm b a] at hb
  rw [hsymm c a, hsymm c b] at hc
  omega

#print axioms arm_residue
#print axioms triple_residue

end HalfCuts
