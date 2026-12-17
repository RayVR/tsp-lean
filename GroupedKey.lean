import DoubleBlocks
import KeyBounds

/-!
# Packed keys for two copies of the graph

Each point has a group number, a slot less than 8, and a key remainder less than 67.
Different points have different packed keys.
The quotient of a packed key by 536 is equal to the group number.
-/

namespace DoubleOrder
open XorTour XorExpansion
noncomputable section

variable {n : ℕ}

def number (g : Group n) : ℕ := (Fintype.equivFin (Group n) g).val

def slot (c : Bool) (v : Block n) : ℕ :=
  (Fintype.equivFin (Bool × Pair)
    (c, match v with | .inl _ => (false, false) | .inr (_, p) => p)).val

def packed (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n) : ℕ :=
  536 * number (groupAt P b x z) + 67 * slot z.1 (block P b x z) +
    key P (flip z.1 b) (flip z.1 x) z.2 % 67

/-- Different groups have different group numbers. -/
theorem number_injective : Function.Injective (number (n := n)) :=
  fun _ _ h => (Fintype.equivFin (Group n)).injective (Fin.ext h)

/-- Each slot is less than 8. -/
theorem slot_lt (c : Bool) (v : Block n) : slot c v < 8 := by
  simpa [slot, Pair] using
    (Fintype.equivFin (Bool × Pair)
      (c, match v with | .inl _ => (false, false) | .inr (_, p) => p)).isLt

/-- The group number and the slot identify the copy bit and the block. -/
theorem block_injective {u v : Block n} {c d : Bool}
    (hg : number (group u) = number (group v)) (hs : slot c u = slot d v) :
    c = d ∧ u = v := by
  have hgroup : group u = group v := number_injective hg
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      simp only [group, Sum.inl.injEq] at hgroup
      have hslot := (Fintype.equivFin (Bool × Pair)).injective (Fin.ext hs)
      simp only [Prod.mk.injEq, and_true] at hslot
      exact ⟨hslot, congrArg Sum.inl hgroup⟩
    | inr b =>
      simp [group] at hgroup
  | inr a =>
    cases v with
    | inl b =>
      simp [group] at hgroup
    | inr b =>
      rcases a with ⟨i, p⟩
      rcases b with ⟨j, q⟩
      simp only [group, Sum.inr.injEq] at hgroup
      have hslot := (Fintype.equivFin (Bool × Pair)).injective (Fin.ext hs)
      simp only [Prod.mk.injEq] at hslot
      exact ⟨hslot.1, congrArg Sum.inr (Prod.ext hgroup hslot.2)⟩

/-- The quotient of the vertex key by 67 is equal to the block number. -/
theorem key_block (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n) :
    key P (flip z.1 b) (flip z.1 x) z.2 / 67 = blockNo (block P b x z) := by
  have hraw : (raw (place P (flip z.1 b) (flip z.1 x)) z.2).2 ≤ 66 :=
    raw_le (place P (flip z.1 b) (flip z.1 x)) z.2
  simp only [key, rank, block]
  split <;> omega

/-- Different points have different packed keys. -/
theorem packed_inj (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) :
    Function.Injective (packed P b x) := by
  intro u v h
  have hsu : slot u.1 (block P b x u) < 8 := slot_lt u.1 (block P b x u)
  have hsv : slot v.1 (block P b x v) < 8 := slot_lt v.1 (block P b x v)
  have hmu : key P (flip u.1 b) (flip u.1 x) u.2 % 67 < 67 := Nat.mod_lt _ (by omega)
  have hmv : key P (flip v.1 b) (flip v.1 x) v.2 % 67 < 67 := Nat.mod_lt _ (by omega)
  simp only [packed] at h
  have hg : number (group (block P b x u)) = number (group (block P b x v)) := by
    change number (groupAt P b x u) = number (groupAt P b x v)
    omega
  have hs : slot u.1 (block P b x u) = slot v.1 (block P b x v) := by omega
  have hm :
      key P (flip u.1 b) (flip u.1 x) u.2 % 67 =
        key P (flip v.1 b) (flip v.1 x) v.2 % 67 := by omega
  obtain ⟨hc, hb⟩ := block_injective hg hs
  have hd :
      key P (flip u.1 b) (flip u.1 x) u.2 / 67 =
        key P (flip v.1 b) (flip v.1 x) v.2 / 67 := by
    rw [key_block P b x u, key_block P b x v, hb]
  have hk :
      key P (flip u.1 b) (flip u.1 x) u.2 =
        key P (flip v.1 b) (flip v.1 x) v.2 := by omega
  rcases u with ⟨c, u'⟩
  rcases v with ⟨d, v'⟩
  dsimp only at hc hk
  subst hc
  exact Prod.ext rfl (key_inj P (flip c b) (flip c x) hk)

/-- The quotient of a packed key by 536 is equal to the group number. -/
theorem packed_bound (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n) :
    packed P b x z / 536 = number (groupAt P b x z) := by
  have hs : slot z.1 (block P b x z) < 8 := slot_lt z.1 (block P b x z)
  have hm : key P (flip z.1 b) (flip z.1 x) z.2 % 67 < 67 := Nat.mod_lt _ (by omega)
  simp only [packed]
  omega

#print axioms number_injective
#print axioms slot_lt
#print axioms block_injective
#print axioms key_block
#print axioms packed_inj
#print axioms packed_bound

end
end DoubleOrder
