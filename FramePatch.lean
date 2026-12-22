import FramePorts

/-!
# Local conditions on a piece with three ports

Each row has one port of color zero. Each other port uses the two colors.
The row index gives the position of the first port and the colors on the
first arms of the other two ports. The twelve rows have equal weights.
-/
namespace RailBridge.Branch
open Finset Paired PairRank
noncomputable section

variable {I L : Type} [DecidableEq I] [Fintype L] [DecidableEq L]
  {g : L → (Fin 3 ⊕ I) × (Fin 3 ⊕ I)} {arm : Fin 3 → Bool → L}

def socketBit (m : Menu) (j : Fin 3) (v : Bool) : Bool :=
  if j = m.1 then false else (if j = m.1+1 then m.2.1 else m.2.2) ^^ v

structure Piece (g : L → (Fin 3 ⊕ I) × (Fin 3 ⊕ I)) (arm : Fin 3 → Bool → L) : Prop where
  ports : ∀ j, star g (.inl j) = univ.image (arm j)
  inj : ∀ j, Function.Injective (arm j)
  end_in : ∀ e, ∃ i, (g e).2 = .inr i

def Both (g : L → (Fin 3 ⊕ I) × (Fin 3 ⊕ I)) (y : Menu → L → Bool) (i : I) : Prop :=
  ∀ m c, ∃ l ∈ star g (.inr i), y m l = c

def differences (y : Menu → L → Bool) (l r : L) : ℕ :=
  (univ.filter fun m => y m l ≠ y m r).card

structure Rows (g : L → (Fin 3 ⊕ I) × (Fin 3 ⊕ I)) (arm : Fin 3 → Bool → L)
    (A D : I → L) (s t : Option I) (a : I) (y : Menu → L → Bool) : Prop where
  port : ∀ m j v, y m (arm j v) = socketBit m j v
  even : ∀ m i, Even (∑ e ∈ star g (.inr i), (y m e).toNat)
  paths : ∀ m c (z : Fin 3 ⊕ I → Bool), Flat g (color (y m) c) z → ∀ v,
    (∃ e ∈ star g v, y m e = c) → z v = z (.inl (m.1+1))
  first : ∀ i, s = some i → Both g y i
  next : s ≠ some a ∧ t ≠ some a ∧ Both g y a
  exact : ∀ i, differences y (A i) (D i) = 8
  upper : ∀ i, ∀ e ∈ star g (.inr i), ∀ f ∈ star g (.inr i), differences y e f ≤ 8
  last : ∀ i, t = some i → ∀ m, y m (A i) = y m (D i) →
    ∀ e ∈ star g (.inr i), y m e = y m (A i)

/-- If the piece contains the two specified vertices, they are different and adjacent. -/
def Near (g : L → (Fin 3 ⊕ I) × (Fin 3 ⊕ I)) (s t : Option I) : Prop :=
  ∀ i j, s = some i → t = some j →
    i ≠ j ∧ (star g (.inr i) ∩ star g (.inr j)).Nonempty

def Flexible (g : L → (Fin 3 ⊕ I) × (Fin 3 ⊕ I)) (arm : Fin 3 → Bool → L) : Prop :=
  ∀ (A D : I → L), (∀ i, A i ∈ star g (.inr i) ∧ D i ∈ star g (.inr i) ∧ A i ≠ D i) →
    ∀ s t, Near g s t → ∃ a y, Rows g arm A D s t a y

end
end RailBridge.Branch
