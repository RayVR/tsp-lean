import ModelCut
import Std.Tactic.BVDecide.Bitblast.BoolExpr.Basic

namespace ModelCut
open Std.Tactic.BVDecide BoolExpr

variable {α : Type} {n w : ℕ}

/-- Count each input bit, constant and gate. Count each use of an expression. -/
def nodes : BoolExpr α → ℕ
  | .literal _ | .const _ => 1
  | .not a => nodes a + 1
  | .gate _ a b => nodes a + nodes b + 1
  | .ite a b c => nodes a + nodes b + nodes c + 1

/-- Start at the low bit. Keep the carry and the result of the comparison on the low bits. -/
def compareSum : ℕ → (ℕ → BoolExpr α) → (ℕ → BoolExpr α) → (ℕ → BoolExpr α) →
    BoolExpr α → BoolExpr α → BoolExpr α
  | 0, _, _, _, carry, le => .gate .or carry le
  | k+1, x, y, z, carry, le =>
    let bit := gate .xor (gate .xor (x 0) (y 0)) carry
    compareSum k (x ∘ Nat.succ) (y ∘ Nat.succ) (z ∘ Nat.succ)
      (.ite (.gate .beq (x 0) (y 0)) (x 0) carry)
      (.ite (.gate .beq (z 0) bit) le (.not (z 0)))

private theorem digit (x y z : ℕ) (a b : Bool) :
    let u := x.testBit 0
    let v := y.testBit 0
    let t := z.testBit 0
    let c := bif u == v then u else a
    let d := bif t == ((u ^^ v) ^^ a) then b else !t
    z / 2 + (!d).toNat ≤ x / 2 + y / 2 + c.toNat ↔
      z + (!b).toNat ≤ x + y + a.toNat := by
  simp only [Nat.testBit_to_div_mod, pow_zero, Nat.div_one]
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;>
    cases a <;> cases b <;> simp [hx, hy, hz] <;> omega

private theorem compareSum_spec (f : α → Bool) (k : ℕ)
    (x y z : ℕ → BoolExpr α) (a b : BoolExpr α)
    (u v t : ℕ) (hu : u < 2^k) (hv : v < 2^k) (ht : t < 2^k)
    (hx : ∀ i, eval f (x i) = u.testBit i) (hy : ∀ i, eval f (y i) = v.testBit i)
    (hz : ∀ i, eval f (z i) = t.testBit i) :
    eval f (compareSum k x y z a b) = true ↔
      t + (!eval f b).toNat ≤ u + v + (eval f a).toNat := by
  induction k generalizing x y z a b u v t with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hu hv ht
    simp only [compareSum, eval_gate, Gate.eval, hu, hv, ht]
    cases eval f a <;> cases eval f b <;> decide
  | succ k ih =>
    rw [pow_succ] at hu hv ht
    rw [compareSum, ih (x ∘ Nat.succ) (y ∘ Nat.succ) (z ∘ Nat.succ) _ _ (u/2) (v/2) (t/2) (by omega) (by omega) (by omega)
      (fun i => (hx (i+1)).trans (Nat.testBit_add_one ..))
      (fun i => (hy (i+1)).trans (Nat.testBit_add_one ..))
      (fun i => (hz (i+1)).trans (Nat.testBit_add_one ..))]
    simp only [eval_ite, eval_gate, eval_not, Gate.eval, hx, hy, hz]
    exact digit u v t _ _

theorem comparison_size (k : ℕ) (x y z : ℕ → BoolExpr α) (a b : BoolExpr α)
    (hx : ∀ i, nodes (x i) = 1) (hy : ∀ i, nodes (y i) = 1)
    (hz : ∀ i, nodes (z i) = 1) :
    nodes (compareSum k x y z a b) ≤
      nodes b + (k + 1) * nodes a + 1 + 9*k + 5*k^2 := by
  induction k generalizing x y z a b with
  | zero => simp [compareSum, nodes, add_comm]
  | succ k ih =>
    rw [compareSum]
    apply le_trans (ih _ _ _ _ _ (fun i => hx (i+1)) (fun i => hy (i+1)) (fun i => hz (i+1)))
    simp only [nodes, hx, hy, hz]
    nlinarith

inductive Wire (n : ℕ)
  | cost (i j : Fin n) (bit : ℕ)
  | potential (i : Fin n) (bit : ℕ)
  | side (i : Fin n)
  | outlier (i : Fin n)

def input (c : Fin n → Fin n → BitVec w) (p : Proposal n w) : Wire n → Bool
  | .cost i j k => (c i j).getLsbD k
  | .potential i k => (p.potential i).getLsbD k
  | .side i => p.side i
  | .outlier i => p.outlier i

private def test (w : ℕ) (x y z : ℕ → BoolExpr α) :=
  compareSum w x y z (.const false) (.const true)

private theorem test_spec (f : α → Bool) (x y z : ℕ → BoolExpr α)
    (u v t : BitVec w) (hx : ∀ i, eval f (x i) = u.getLsbD i)
    (hy : ∀ i, eval f (y i) = v.getLsbD i) (hz : ∀ i, eval f (z i) = t.getLsbD i) :
    eval f (test w x y z) = true ↔ t.toNat ≤ u.toNat + v.toNat := by
  simpa [test] using compareSum_spec f w x y z (.const false) (.const true)
    u.toNat v.toNat t.toNat u.isLt v.isLt t.isLt hx hy hz

private def pair (w : ℕ) (i j : Fin n) : BoolExpr (Wire n) :=
  let a := fun k => literal (Wire.cost i j k)
  let b := fun k => literal (Wire.cost j i k)
  let zero := fun _ => const false
  let bound := test w (fun k => literal (.potential i k)) (fun k => literal (.potential j k)) a
  let skip := gate .or (const (decide (i = j))) (gate .or (literal (.outlier i)) (literal (.outlier j)))
  gate .and (gate .and (test w a zero b) (test w b zero a))
    (gate .or skip (gate .beq (gate .beq (literal (.side i)) (literal (.side j))) bound))

private theorem pair_spec (c : Fin n → Fin n → BitVec w) (p : Proposal n w) (i j : Fin n) :
    eval (input c p) (pair w i j) = true ↔ c i j = c j i ∧
    (i ≠ j → p.outlier i = false → p.outlier j = false →
      ((c i j).toNat ≤ (p.potential i).toNat + (p.potential j).toNat ↔
        p.side i = p.side j)) := by
  have z : ∀ k, eval (input c p) (.const false) = (0 : BitVec w).getLsbD k := by simp
  have a (u v : Fin n) (k) :
      eval (input c p) (.literal (.cost u v k)) = (c u v).getLsbD k := rfl
  have b (u : Fin n) (k) :
      eval (input c p) (.literal (.potential u k)) = (p.potential u).getLsbD k := rfl
  simp only [pair, eval_gate, Gate.eval, Bool.and_eq_true, Bool.or_eq_true,
    test_spec _ _ _ _ _ _ _ (a i j) z (a j i), test_spec _ _ _ _ _ _ _ (a j i) z (a i j),
    (show (0 : BitVec w).toNat = 0 from rfl), Nat.add_zero, beq_iff_eq,
    eval_const, eval_literal, input, decide_eq_true_eq]
  rw [Bool.eq_iff_iff (a := p.side i == p.side j), test_spec _ _ _ _ _ _ _ (b i) (b j) (a i j)]
  rw [BitVec.toNat_eq, eq_comm (a := (c i j).toNat), le_antisymm_iff (a := (c j i).toNat)]
  simp only [beq_iff_eq, Bool.eq_false_iff]
  tauto

private theorem pair_size (w : ℕ) (i j : Fin n) :
    nodes (pair w i j) ≤ 15*w^2 + 30*w + 21 := by
  unfold pair test
  simp only [nodes]
  have h (x y z : ℕ → BoolExpr (Wire n)) (hx : ∀ k, nodes (x k) = 1)
      (hy : ∀ k, nodes (y k) = 1) (hz : ∀ k, nodes (z k) = 1) :=
    comparison_size w x y z (.const false) (.const true) hx hy hz
  have a (u v : Fin n) (k : ℕ) : nodes (literal (Wire.cost u v k)) = 1 := rfl
  have b (u : Fin n) (k : ℕ) : nodes (literal (Wire.potential u k)) = 1 := rfl
  have z (_ : ℕ) : nodes (const false : BoolExpr (Wire n)) = 1 := rfl
  have h₁ := h _ _ _ (a i j) z (a j i)
  have h₂ := h _ _ _ (a j i) z (a i j)
  have h₃ := h _ _ _ (b i) (b j) (a i j)
  simp only [nodes] at h₁ h₂ h₃
  omega

private def conjunction {β : Type} (g : β → BoolExpr α) (xs : List β) : BoolExpr α :=
  xs.foldr (fun i e => gate .and (g i) e) (const true)

private theorem conjunction_spec {β : Type} (f : α → Bool) (g : β → BoolExpr α) (xs : List β) :
    eval f (conjunction g xs) = true ↔ ∀ i ∈ xs, eval f (g i) = true := by
  induction xs with
  | nil => simp [conjunction]
  | cons a xs ih => simp [conjunction, Gate.eval] at ih ⊢; exact fun _ => ih

private theorem conjunction_size {β : Type} (g : β → BoolExpr α) (xs : List β)
    (m : ℕ) (h : ∀ i, nodes (g i) ≤ m) :
    nodes (conjunction g xs) ≤ xs.length * (m + 1) + 1 := by
  induction xs with
  | nil => simp [conjunction, nodes]
  | cons a xs ih =>
    simp only [conjunction, List.foldr_cons, nodes, List.length_cons, Nat.succ_mul] at ih ⊢
    have := h a
    omega

/-- The formula depends only on the number of vertices and the bit width. -/
def circuit (n w : ℕ) : BoolExpr (Wire n) :=
  conjunction (fun i => conjunction (pair w i) (List.finRange n)) (List.finRange n)

theorem circuit_correct (c : Fin n → Fin n → BitVec w) (p : Proposal n w) :
    eval (input c p) (circuit n w) = verify c p := by
  apply Bool.eq_iff_iff.mpr
  simp [circuit, conjunction_spec, pair_spec, verify]

/-- This polynomial gives a bound on the bit operations for one proposal. The formula uses gates with at most three inputs. -/
theorem circuit_size (n w : ℕ) :
    nodes (circuit n w) ≤ n * (n * (15*w^2 + 30*w + 22) + 2) + 1 := by
  simpa only [List.length_finRange, ← Nat.add_assoc] using
    conjunction_size (fun i => conjunction (pair w i) (List.finRange n)) (List.finRange n) _
      (fun i => conjunction_size (pair w i) (List.finRange n) _ (pair_size w i))

#print axioms circuit_correct
#print axioms circuit_size

end ModelCut
