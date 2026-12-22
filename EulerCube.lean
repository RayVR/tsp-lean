import TurnAlternative

/-!
# An algebraic obstruction to the Euler-switch rule

This symmetric binary matrix has odd off-diagonal row sums.
Each nonzero vector has four or more active coordinates in the union of the two supports.

No permitted diagonal basis change gives a switch for root `0` and excluded index `2`.
The result concerns the matrix test alone. Its cube graph has no chord representation.
-/

namespace RailBridge.EulerCube

abbrev Vertex := Fin 8

set_option maxRecDepth 8000

/-- The rows of the marked-difference matrix. -/
def row : Vertex → Nat
  | 0 => 26
  | 1 => 99
  | 2 => 224
  | 3 => 169
  | 4 => 209
  | 5 => 46
  | 6 => 86
  | 7 => 156

def dot (a b : Nat) : Bool :=
  xor (xor (xor (xor (xor (xor (xor
    (a.testBit 0 && b.testBit 0)
    (a.testBit 1 && b.testBit 1))
    (a.testBit 2 && b.testBit 2))
    (a.testBit 3 && b.testBit 3))
    (a.testBit 4 && b.testBit 4))
    (a.testBit 5 && b.testBit 5))
    (a.testBit 6 && b.testBit 6))
    (a.testBit 7 && b.testBit 7)

/-- A diagonal change replaces the turn coordinate by `x + D B x`. -/
def changedTurn (change x : Nat) : Nat :=
  ∑ i : Vertex,
    if x.testBit i.val ^^ (change.testBit i.val && dot (row i) x) then 2 ^ i.val else 0

def certifiedPreimages : Fin 16 → Fin 128 → Nat := ![
  ![
    1, 2, 4, 8, 16, 32, 64, 128, 1, 3, 4, 9, 17, 32, 64, 128,
    0, 0, 4, 8, 16, 0, 0, 128, 2, 3, 4, 10, 18, 35, 67, 128,
    1, 2, 4, 8, 16, 36, 68, 132, 1, 3, 4, 9, 17, 36, 68, 132,
    0, 0, 4, 8, 16, 0, 0, 132, 2, 3, 4, 10, 18, 39, 71, 132,
    0, 2, 4, 0, 16, 0, 64, 0, 8, 10, 4, 9, 24, 41, 64, 137,
    0, 0, 4, 0, 16, 0, 0, 0, 2, 0, 4, 0, 18, 35, 0, 0,
    0, 2, 4, 0, 16, 0, 68, 0, 8, 10, 4, 9, 24, 45, 68, 141,
    0, 0, 4, 0, 16, 0, 0, 0, 2, 0, 4, 0, 18, 39, 0, 0
  ],
  ![
    0, 2, 4, 8, 0, 32, 0, 0, 16, 18, 4, 24, 17, 32, 81, 145,
    0, 0, 4, 8, 0, 0, 0, 0, 2, 0, 4, 10, 0, 0, 67, 0,
    0, 2, 4, 8, 0, 36, 0, 0, 16, 18, 4, 24, 17, 36, 85, 149,
    0, 0, 4, 8, 0, 0, 0, 0, 2, 0, 4, 10, 0, 0, 71, 0,
    0, 2, 4, 0, 0, 0, 0, 0, 8, 10, 4, 0, 0, 0, 0, 137,
    0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0,
    0, 2, 4, 0, 0, 0, 0, 0, 8, 10, 4, 0, 0, 0, 0, 141,
    0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0
  ],
  ![
    1, 0, 0, 0, 16, 0, 64, 128, 1, 0, 0, 0, 17, 0, 64, 128,
    33, 32, 6, 10, 16, 2, 96, 128, 33, 32, 39, 10, 49, 35, 96, 128,
    1, 38, 32, 44, 16, 36, 96, 160, 1, 39, 32, 45, 17, 36, 96, 160,
    39, 38, 6, 10, 16, 2, 96, 134, 0, 0, 0, 10, 0, 0, 71, 0,
    33, 10, 12, 32, 16, 8, 64, 160, 33, 10, 45, 32, 49, 41, 64, 160,
    33, 0, 6, 0, 16, 2, 0, 0, 33, 0, 39, 0, 49, 35, 0, 0,
    45, 10, 12, 44, 16, 8, 76, 160, 0, 10, 0, 0, 0, 0, 0, 141,
    39, 0, 6, 0, 16, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ],
  ![
    0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 17, 0, 81, 145,
    0, 32, 6, 10, 0, 2, 0, 0, 16, 32, 22, 10, 49, 18, 81, 177,
    0, 38, 32, 44, 0, 36, 0, 0, 16, 54, 32, 60, 17, 36, 113, 177,
    0, 38, 6, 10, 0, 2, 0, 0, 16, 54, 22, 10, 39, 18, 71, 177,
    0, 10, 12, 32, 0, 8, 0, 0, 16, 10, 28, 32, 49, 24, 113, 145,
    0, 0, 6, 0, 0, 2, 0, 0, 16, 0, 22, 0, 49, 18, 0, 0,
    0, 10, 12, 44, 0, 8, 0, 0, 16, 10, 28, 60, 45, 24, 113, 141,
    0, 0, 6, 0, 0, 2, 0, 0, 16, 0, 22, 0, 39, 18, 0, 0
  ],
  ![
    1, 0, 0, 8, 0, 32, 0, 128, 1, 0, 0, 9, 0, 32, 0, 128,
    65, 64, 6, 8, 18, 96, 2, 128, 65, 64, 71, 73, 18, 96, 67, 128,
    1, 70, 64, 8, 84, 96, 68, 192, 1, 71, 64, 9, 85, 96, 68, 192,
    71, 70, 6, 8, 18, 96, 2, 134, 0, 0, 0, 0, 18, 39, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 9, 0, 41, 0, 137,
    0, 64, 6, 0, 18, 0, 2, 0, 8, 64, 14, 73, 18, 41, 10, 201,
    0, 70, 64, 0, 84, 0, 68, 0, 8, 78, 64, 9, 92, 105, 68, 201,
    0, 70, 6, 0, 18, 0, 2, 0, 8, 78, 14, 71, 18, 39, 10, 201
  ],
  ![
    65, 18, 20, 8, 64, 32, 16, 192, 65, 18, 85, 73, 64, 32, 81, 192,
    65, 0, 6, 8, 0, 0, 2, 0, 65, 0, 71, 73, 0, 0, 67, 0,
    85, 18, 20, 8, 84, 52, 16, 192, 0, 18, 0, 0, 0, 0, 0, 149,
    71, 0, 6, 8, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 18, 20, 0, 64, 0, 16, 0, 8, 18, 28, 73, 64, 105, 24, 137,
    0, 0, 6, 0, 0, 0, 2, 0, 8, 0, 14, 73, 0, 0, 10, 0,
    0, 18, 20, 0, 84, 0, 16, 0, 8, 18, 28, 85, 92, 105, 24, 149,
    0, 0, 6, 0, 0, 0, 2, 0, 8, 0, 14, 71, 0, 0, 10, 0
  ],
  ![
    1, 0, 0, 0, 0, 0, 0, 128, 1, 0, 0, 0, 0, 0, 0, 128,
    33, 32, 6, 0, 0, 0, 0, 128, 33, 32, 39, 0, 0, 0, 0, 128,
    1, 38, 32, 0, 0, 0, 0, 160, 1, 39, 32, 0, 0, 0, 0, 160,
    39, 38, 6, 0, 0, 0, 0, 134, 0, 0, 0, 0, 0, 0, 0, 0,
    33, 0, 0, 32, 0, 8, 0, 160, 33, 0, 0, 32, 0, 41, 0, 160,
    33, 64, 6, 96, 26, 8, 10, 224, 33, 64, 39, 96, 59, 41, 10, 224,
    97, 70, 64, 96, 92, 8, 76, 160, 97, 39, 64, 96, 92, 105, 45, 160,
    39, 70, 6, 96, 26, 8, 10, 230, 0, 0, 0, 71, 0, 0, 10, 0
  ],
  ![
    65, 0, 0, 0, 64, 0, 16, 192, 65, 0, 0, 0, 64, 0, 81, 192,
    65, 32, 6, 26, 96, 18, 16, 224, 65, 32, 71, 91, 96, 18, 81, 224,
    97, 38, 32, 60, 96, 52, 16, 192, 97, 71, 32, 60, 96, 85, 113, 192,
    71, 38, 6, 26, 96, 18, 16, 230, 0, 0, 0, 0, 39, 18, 0, 0,
    97, 26, 28, 32, 64, 8, 16, 224, 97, 123, 28, 32, 64, 105, 113, 224,
    0, 0, 6, 0, 0, 8, 10, 224, 26, 123, 28, 91, 59, 18, 10, 224,
    97, 26, 28, 60, 92, 8, 16, 252, 97, 123, 28, 60, 92, 105, 113, 252,
    0, 0, 6, 0, 0, 8, 10, 230, 26, 123, 28, 71, 39, 18, 10, 252
  ],
  ![
    1, 2, 0, 0, 0, 32, 64, 0, 1, 3, 0, 0, 0, 32, 64, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 35, 67, 0,
    1, 2, 128, 140, 148, 160, 192, 132, 1, 3, 128, 141, 149, 160, 192, 132,
    0, 0, 128, 140, 148, 0, 0, 132, 2, 3, 128, 142, 150, 163, 195, 132,
    129, 2, 12, 128, 24, 160, 64, 8, 129, 131, 141, 128, 24, 160, 64, 137,
    0, 0, 12, 128, 24, 0, 0, 8, 2, 131, 14, 128, 24, 35, 195, 10,
    141, 2, 12, 140, 24, 160, 76, 8, 0, 0, 0, 0, 24, 45, 0, 0,
    0, 0, 12, 140, 24, 0, 0, 8, 2, 141, 14, 142, 24, 45, 195, 10
  ],
  ![
    129, 2, 20, 24, 128, 32, 192, 16, 129, 131, 149, 24, 128, 32, 192, 145,
    0, 0, 20, 24, 128, 0, 0, 16, 2, 131, 22, 24, 128, 163, 67, 18,
    149, 2, 20, 24, 148, 52, 192, 16, 0, 0, 0, 24, 0, 0, 85, 0,
    0, 0, 20, 24, 148, 0, 0, 16, 2, 149, 22, 24, 150, 163, 85, 18,
    129, 2, 12, 0, 0, 0, 0, 8, 129, 131, 141, 0, 0, 0, 0, 137,
    0, 0, 12, 0, 0, 0, 0, 8, 2, 131, 14, 0, 0, 0, 0, 10,
    141, 2, 12, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 12, 0, 0, 0, 0, 8, 2, 141, 14, 0, 0, 0, 0, 10
  ],
  ![
    1, 0, 0, 0, 0, 0, 64, 0, 1, 0, 0, 0, 0, 0, 64, 0,
    33, 32, 0, 0, 0, 2, 96, 0, 33, 32, 0, 0, 0, 35, 96, 0,
    1, 0, 32, 44, 0, 0, 96, 0, 1, 0, 32, 45, 0, 0, 96, 0,
    161, 160, 128, 140, 150, 2, 96, 134, 161, 160, 128, 45, 150, 163, 96, 39,
    33, 0, 12, 32, 0, 0, 64, 0, 33, 0, 45, 32, 0, 0, 64, 0,
    33, 160, 12, 128, 26, 2, 224, 10, 33, 160, 45, 128, 59, 35, 224, 10,
    45, 0, 12, 44, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    45, 160, 12, 140, 26, 2, 236, 10, 0, 141, 0, 0, 0, 0, 0, 10
  ],
  ![
    129, 0, 0, 0, 128, 0, 192, 16, 129, 0, 0, 0, 128, 0, 192, 145,
    161, 32, 22, 26, 128, 2, 224, 16, 161, 32, 22, 187, 128, 163, 224, 177,
    161, 54, 32, 44, 160, 52, 192, 16, 161, 54, 32, 141, 160, 149, 192, 177,
    161, 54, 22, 26, 150, 2, 246, 16, 161, 54, 22, 187, 150, 163, 246, 177,
    129, 26, 12, 32, 160, 24, 224, 16, 129, 155, 141, 32, 160, 24, 224, 145,
    0, 0, 12, 0, 0, 2, 224, 10, 26, 155, 22, 187, 59, 24, 224, 10,
    141, 26, 12, 44, 160, 24, 236, 16, 0, 0, 0, 0, 45, 24, 0, 0,
    0, 0, 12, 0, 0, 2, 236, 10, 26, 141, 22, 187, 45, 24, 246, 10
  ],
  ![
    1, 0, 0, 0, 0, 32, 0, 0, 1, 0, 0, 0, 0, 32, 0, 0,
    65, 64, 0, 0, 0, 96, 2, 0, 65, 64, 0, 0, 0, 96, 67, 0,
    1, 0, 64, 0, 84, 96, 0, 0, 1, 0, 64, 0, 85, 96, 0, 0,
    193, 192, 128, 142, 148, 96, 2, 134, 193, 192, 128, 142, 85, 96, 195, 71,
    129, 0, 0, 128, 0, 160, 0, 8, 129, 0, 0, 128, 0, 160, 0, 137,
    193, 64, 14, 128, 26, 224, 2, 8, 193, 64, 14, 128, 219, 224, 195, 201,
    193, 78, 64, 192, 84, 160, 76, 8, 193, 78, 64, 192, 149, 160, 141, 201,
    193, 78, 14, 142, 26, 238, 2, 8, 193, 78, 14, 142, 219, 238, 195, 201
  ],
  ![
    65, 0, 20, 0, 64, 32, 0, 0, 65, 0, 85, 0, 64, 32, 0, 0,
    65, 192, 20, 26, 128, 224, 2, 18, 65, 192, 85, 91, 128, 224, 67, 18,
    85, 0, 20, 0, 84, 52, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    85, 192, 20, 26, 148, 244, 2, 18, 0, 149, 0, 0, 0, 0, 0, 18,
    129, 26, 20, 192, 64, 224, 24, 8, 129, 155, 149, 192, 64, 224, 24, 137,
    0, 0, 14, 0, 0, 224, 2, 8, 26, 155, 14, 91, 219, 224, 24, 18,
    149, 26, 20, 192, 84, 244, 24, 8, 0, 0, 0, 85, 0, 0, 24, 0,
    0, 0, 14, 0, 0, 238, 2, 8, 26, 149, 14, 85, 219, 238, 24, 18
  ],
  ![
    1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    33, 32, 0, 0, 0, 0, 0, 0, 33, 32, 0, 0, 0, 0, 0, 0,
    1, 0, 32, 0, 0, 0, 0, 0, 1, 0, 32, 0, 0, 0, 0, 0,
    161, 160, 128, 0, 0, 0, 0, 134, 161, 160, 128, 0, 0, 0, 0, 39,
    33, 0, 0, 32, 0, 0, 0, 0, 33, 0, 0, 32, 0, 0, 0, 0,
    33, 64, 0, 96, 26, 0, 0, 0, 33, 64, 0, 96, 59, 0, 0, 0,
    97, 0, 64, 96, 0, 0, 76, 0, 97, 0, 64, 96, 0, 0, 45, 0,
    193, 160, 224, 96, 26, 238, 236, 230, 193, 160, 224, 96, 219, 238, 45, 39
  ],
  ![
    65, 0, 0, 0, 64, 0, 0, 0, 65, 0, 0, 0, 64, 0, 0, 0,
    65, 32, 0, 26, 96, 0, 0, 0, 65, 32, 0, 91, 96, 0, 0, 0,
    97, 0, 32, 0, 96, 52, 0, 0, 97, 0, 32, 0, 96, 85, 0, 0,
    161, 192, 224, 26, 96, 244, 246, 230, 161, 192, 224, 187, 96, 85, 246, 71,
    97, 26, 0, 32, 64, 0, 0, 0, 97, 123, 0, 32, 64, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 26, 123, 0, 91, 59, 0, 0, 0,
    97, 26, 224, 192, 160, 244, 236, 252, 97, 123, 224, 192, 160, 149, 141, 252,
    0, 0, 224, 0, 0, 238, 236, 230, 26, 123, 224, 187, 219, 238, 246, 252
  ]]

/-- A certified preimage of one basis vector. -/
def certifiedPreimage (change : Fin 256) (j : Vertex) : Nat :=
  certifiedPreimages ⟨change.val / 16, by omega⟩
    ⟨change.val % 16 * 8 + j.val, by omega⟩

/-- A change is permitted when its turn map is injective. -/
def ValidChange (change : Fin 256) : Prop :=
  ∀ x y : Fin 256, changedTurn change.val x.val = changedTurn change.val y.val → x = y

def RightInverse (change : Fin 256) (P : Vertex → ℕ) : Prop :=
  ∀ j : Vertex, P j < 256 ∧ changedTurn change.val (P j) = 2 ^ j.val

private instance (change : Fin 256) (P : Vertex → ℕ) : Decidable (RightInverse change P) := by
  unfold RightInverse
  infer_instance

/-- Entry of `B P` for the given columns of a candidate inverse `P`. -/
def entry (P : Vertex → ℕ) (i j : Vertex) : ZMod 2 :=
  if dot (row i) (P j) then 1 else 0

def Contact (P : Vertex → ℕ) (root v : Vertex) : Prop :=
  root ≠ v ∧ entry P v root = 1

def Usable (P : Vertex → ℕ) (root excluded v : Vertex) : Prop :=
  Contact P root v ∧ v ≠ excluded

private instance (P : Vertex → ℕ) (root v : Vertex) : Decidable (Contact P root v) := by
  unfold Contact
  infer_instance

private instance (P : Vertex → ℕ) (root excluded v : Vertex) :
    Decidable (Usable P root excluded v) := by
  unfold Usable
  infer_instance

def SelectedSwitch (P : Vertex → ℕ) (root excluded : Vertex) (q : Vertex → ZMod 2) : Prop :=
  (∀ v, ¬ Usable P root excluded v → q v = 0) ∧
    ∀ v, ¬ Contact P root v → ∑ u, entry P v u * q u = 1

def Obstruction (P : Vertex → ℕ) (root excluded : Vertex) (w : Vertex → ZMod 2) : Prop :=
  (∑ v, w v) = 1 ∧
    (∀ v, Contact P root v → w v = 0) ∧
    ∀ u, Usable P root excluded u → ∑ v, w v * entry P v u = 0

private instance (P : Vertex → ℕ) (root excluded : Vertex) (w : Vertex → ZMod 2) :
    Decidable (Obstruction P root excluded w) := by
  unfold Obstruction
  let d₁ : Decidable ((∑ v, w v) = 1) := inferInstance
  let d₂ : Decidable (∀ v, Contact P root v → w v = 0) := inferInstance
  let d₃ : Decidable (∀ u, Usable P root excluded u →
      ∑ v, w v * entry P v u = 0) := inferInstance
  exact @instDecidableAnd _ _ d₁ (@instDecidableAnd _ _ d₂ d₃)

theorem Obstruction.no_switch {P : Vertex → ℕ} {root excluded : Vertex}
    {w : Vertex → ZMod 2} (h : Obstruction P root excluded w) :
    ¬ ∃ q, SelectedSwitch P root excluded q := by
  rintro ⟨q,hq⟩
  have hterm (v : Vertex) :
      w v * (∑ u, entry P v u * q u) = w v := by
    by_cases hv : Contact P root v
    · rw [h.2.1 v hv, zero_mul]
    · rw [hq.2 v hv, mul_one]
  apply one_ne_zero (α := ZMod 2)
  calc
    1 = ∑ v, w v := h.1.symm
    _ = ∑ v, w v * (∑ u, entry P v u * q u) := by
      apply Finset.sum_congr rfl
      intro v _
      exact (hterm v).symm
    _ = ∑ u, (∑ v, w v * entry P v u) * q u := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_mul]
      simp only [mul_assoc]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu : Usable P root excluded u
      · rw [h.2.2 u hu, zero_mul]
      · rw [hq.1 u hu, mul_zero]

/-- The matrix is symmetric. -/
theorem symmetric : ∀ i j : Vertex, (row i).testBit j.val = (row j).testBit i.val := by
  decide

/-- Each off-diagonal row has odd cardinality. -/
theorem odd_off_diagonal : ∀ i : Vertex,
    Odd ((Finset.univ.filter fun j : Vertex => i ≠ j ∧ (row i).testBit j.val).card) := by
  decide

/-- Each nonzero vector has four or more active coordinates. -/
theorem support_four : ∀ x : Fin 256, x.val ≠ 0 →
    4 ≤ (Finset.univ.filter fun i : Vertex =>
      x.val.testBit i.val || dot (row i) x.val).card := by
  decide

def collisionX : Fin 256 → Fin 256 := ![
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2,
  0, 0, 0, 2, 0, 0, 0, 2, 0, 8, 0, 2, 0, 8, 0, 2,
  0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 2, 2, 0, 13, 2, 2,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2,
  0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2, 2, 0, 21, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2,
  0, 0, 32, 32, 32, 32, 32, 7, 0, 0, 0, 0, 0, 0, 0, 7,
  0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 10, 0, 0, 0, 10, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0,
  0, 0, 0, 0, 0, 21, 0, 0, 8, 8, 0, 8, 8, 8, 0, 8,
  0, 0, 0, 0, 32, 32, 0, 0, 32, 32, 0, 0, 32, 13, 0, 13,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 13, 10, 0,
  0, 0, 0, 0, 64, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  64, 64, 0, 0, 64, 21, 0, 21, 0, 0, 10, 0, 0, 21, 10, 0,
  0, 0, 32, 32, 32, 32, 32, 32, 0, 0, 96, 96, 32, 32, 0, 0,
  0, 0, 96, 96, 64, 64, 0, 0, 96, 96, 10, 96, 0, 0, 10, 0]

def collisionY : Fin 256 → Fin 256 := ![
  0, 0, 2, 0, 0, 0, 2, 0, 8, 0, 2, 8, 8, 0, 2, 8,
  16, 0, 2, 16, 16, 0, 2, 16, 8, 16, 2, 8, 8, 16, 2, 8,
  32, 32, 0, 0, 0, 0, 0, 32, 0, 0, 8, 8, 0, 32, 8, 8,
  16, 32, 16, 0, 16, 0, 16, 0, 16, 0, 8, 8, 16, 0, 8, 8,
  64, 64, 0, 0, 0, 0, 0, 64, 8, 64, 8, 0, 8, 0, 8, 0,
  0, 0, 16, 16, 0, 64, 16, 16, 8, 0, 8, 16, 8, 0, 8, 16,
  32, 32, 64, 64, 64, 64, 64, 32, 64, 64, 0, 0, 0, 0, 0, 32,
  32, 32, 0, 0, 0, 0, 0, 64, 0, 0, 16, 0, 0, 0, 16, 0,
  128, 128, 2, 128, 0, 0, 2, 0, 0, 0, 2, 0, 0, 128, 2, 0,
  0, 0, 2, 0, 0, 128, 2, 0, 16, 16, 2, 16, 16, 16, 2, 16,
  32, 32, 128, 128, 128, 128, 0, 0, 128, 128, 0, 0, 128, 32, 0, 32,
  32, 32, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 128, 16, 0,
  64, 64, 128, 128, 128, 128, 0, 0, 64, 64, 0, 0, 0, 0, 0, 0,
  128, 128, 0, 0, 128, 64, 0, 64, 0, 0, 16, 0, 0, 128, 16, 0,
  32, 32, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 0, 0,
  32, 32, 128, 128, 128, 128, 0, 0, 128, 128, 16, 128, 0, 0, 16, 0]

def obstructionMask : Fin 256 → Nat := ![
  4, 4, 2, 28, 4, 4, 2, 28, 4, 22, 2, 8, 4, 22, 2, 8,
  4, 14, 2, 16, 4, 14, 2, 16, 4, 16, 1, 1, 4, 16, 1, 1,
  2, 4, 8, 8, 196, 196, 73, 16, 2, 2, 8, 8, 131, 16, 8, 1,
  1, 14, 8, 2, 16, 4, 16, 42, 2, 8, 8, 2, 16, 38, 8, 8,
  2, 4, 16, 16, 164, 164, 49, 8, 1, 22, 8, 2, 8, 4, 8, 82,
  2, 2, 16, 16, 131, 8, 16, 1, 2, 16, 8, 2, 8, 70, 8, 16,
  1, 1, 1, 1, 16, 8, 49, 1, 2, 2, 64, 64, 140, 140, 73, 16,
  2, 2, 32, 32, 148, 148, 49, 8, 4, 4, 2, 100, 4, 4, 11, 100,
  4, 4, 1, 28, 100, 100, 2, 4, 16, 16, 2, 8, 49, 2, 2, 148,
  8, 8, 2, 16, 73, 2, 2, 140, 16, 16, 2, 8, 16, 1, 2, 16,
  1, 1, 4, 8, 16, 2, 70, 70, 1, 1, 73, 73, 49, 1, 131, 16,
  2, 8, 4, 4, 82, 82, 4, 4, 32, 32, 8, 64, 49, 2, 11, 164,
  1, 1, 4, 16, 8, 2, 38, 38, 2, 16, 4, 4, 42, 42, 4, 4,
  1, 1, 49, 49, 73, 1, 131, 8, 49, 49, 4, 32, 73, 2, 4, 196,
  1, 1, 1, 1, 1, 1, 32, 8, 1, 1, 4, 64, 32, 2, 14, 14,
  1, 1, 4, 32, 64, 2, 22, 22, 4, 4, 1, 100, 28, 28, 11, 4]

def witness (change : Fin 256) (v : Vertex) : ZMod 2 :=
  if (obstructionMask change).testBit v.val then 1 else 0

def ChangeCertificate (change : Fin 256) : Prop :=
  (RightInverse change (certifiedPreimage change) ∧
      Obstruction (certifiedPreimage change) 0 2 (witness change)) ∨
    collisionX change ≠ collisionY change ∧
      changedTurn change.val (collisionX change).val =
        changedTurn change.val (collisionY change).val

private instance (change : Fin 256) : Decidable (ChangeCertificate change) := by
  unfold ChangeCertificate
  infer_instance

set_option maxHeartbeats 16000000 in
/-- Each mask gives an inverse and an obstruction, or a collision. -/
theorem change_certificate : ∀ change : Fin 256, ChangeCertificate change := by
  intro change
  fin_cases change <;> decide +kernel

/-- Each permitted change uses the certified inverse columns. -/
theorem obstruction_certificate (change : Fin 256) (hchange : ValidChange change) :
    RightInverse change (certifiedPreimage change) ∧
      Obstruction (certifiedPreimage change) 0 2 (witness change) := by
  rcases change_certificate change with h | ⟨hne, heq⟩
  · exact h
  · exact False.elim (hne (hchange (collisionX change) (collisionY change) heq))

/-- No permitted basis change has a selected switch. -/
theorem no_switch (change : Fin 256) (h : ValidChange change) (P : Vertex → ℕ)
    (hP : RightInverse change P) : ¬ ∃ q, SelectedSwitch P 0 2 q := by
  have hi := obstruction_certificate change h
  have he : P = certifiedPreimage change := by
    funext j
    exact congrArg Fin.val (h ⟨P j,(hP j).1⟩ ⟨_,(hi.1 j).1⟩ ((hP j).2.trans (hi.1 j).2.symm))
  rw [he]
  exact hi.2.no_switch

#print axioms symmetric
#print axioms odd_off_diagonal
#print axioms support_four
#print axioms Obstruction.no_switch
#print axioms change_certificate
#print axioms obstruction_certificate
#print axioms no_switch

end RailBridge.EulerCube
