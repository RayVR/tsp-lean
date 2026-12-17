import SplitPrices
import HalfRounding
import Mathlib.Algebra.Order.Floor.Div

/-!
# Complementary forms of a rank-one cut

Add copies of singleton splits until the degree offsets and split
depths have constant sum. The coefficient plus the new half distance
is constant. The same identity holds for the right side.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [DecidableEq V]

def depth (M : Multiset (Finset V)) (v : V) : ℕ :=
  (M.map fun S => if v ∈ S then 1 else 0).sum

theorem length_depth (L : List (Finset V)) (a b : V) :
    lengthSum (↑L) a b + 2 * (L.map fun S => inside S a b).sum =
      depth (↑L) a + depth (↑L) b := by
  induction L with
  | nil => simp [lengthSum,depth]
  | cons S L ih =>
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp [depth,lengthSum,across,inside,ha,hb] at * <;> omega

private theorem complementary_quotients {u v k N : ℕ} (hk : 0 < k) (he : u + v = k*N) :
    u / k + v ⌈/⌉ k = N := by
  have ha : k * (u / k) ≤ u := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hb : v ≤ k * (v ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hk).mp le_rfl
  have hu : u / k ≤ N := Nat.le_of_mul_le_mul_left (by omega) hk
  have h1 : v ⌈/⌉ k ≤ N - u / k := by
    rw [ceilDiv_le_iff_le_mul hk, Nat.mul_sub]
    omega
  have h2 : N - v ⌈/⌉ k ≤ u / k := by
    rw [Nat.le_div_iff_mul_le hk,mul_comm,Nat.mul_sub]
    omega
  omega

variable [Fintype V] {x : V → V → ℝ}

theorem large.proper {S : Finset V} (h : large S) : S.Nonempty ∧ S ≠ univ :=
  ⟨card_pos.mp (lt_of_lt_of_le (by decide) h.1),fun e => by simpa [e] using h.2⟩

private theorem depth_sum (L : List (Finset V)) (hl : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ) :
    (∑ v : V, depth (↑L) v) = L.length + (L.map fun S => S.card - 1).sum := by
  induction L with
  | nil => simp [depth]
  | cons S L ih =>
    have hs := card_pos.mpr (hl S (by simp)).1
    have h := ih fun T ht => hl T (by simp [ht])
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [show (∑ v : V, depth (↑(S :: L)) v) = S.card + ∑ v : V, depth (↑L) v by
      simp [depth,sum_add_distrib]]
    omega

theorem complement_round_iff (hx : SubtourFeasible x) {k : ℕ} (hk : 0 < k)
    (L : List (Finset V)) (h : V → ℕ) (b N : ℕ) (q : V → ℕ) (M : Multiset (Finset V))
    (hl : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (hdepth : ∀ a, depth (↑L) a + b + 2*h a + q a = k*N)
    (hlen : ∀ a b, a ≠ b → lengthSum M a b = lengthSum (↑L) a b + q a + q b)
    (hcard : M.card = L.length + ∑ a, q a) :
    objective (fun u v => ((coeff L h b u v / k : ℕ) : ℝ)) x ≤ ((rhs L h b / k : ℕ) : ℝ) ↔
      ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (fun a b => ((halfDist M a b ⌈/⌉ k : ℕ) : ℝ)) x := by
  have hcost (a d : V) (had : a ≠ d) : coeff L h b a d + halfDist M a d = k*N := by
    have he := length_depth L a d
    have ha := hdepth a
    have hd := hdepth d
    unfold coeff halfDist
    rw [hlen a d had]
    omega
  have htotal : rhs L h b + M.card = k*(N * Fintype.card V) := by
    have he := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hdepth v)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum,
      depth_sum L hl] at he
    unfold rhs
    rw [hcard]
    linarith
  have hobj :
      objective (fun a d => ((coeff L h b a d / k : ℕ) : ℝ)) x +
      objective (fun a d => ((halfDist M a d ⌈/⌉ k : ℕ) : ℝ)) x = (N : ℝ) * Fintype.card V := by
    rw [← objective_add, ← objective_const hx]
    unfold objective
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
    by_cases had : a = d
    · simp [had,hx.diag_zero]
    dsimp only
    rw [← Nat.cast_add,complementary_quotients hk (hcost a d had)]
  have he : ((rhs L h b / k : ℕ) : ℝ) + ((M.card ⌈/⌉ k : ℕ) : ℝ) =
      (N : ℝ) * Fintype.card V := by exact_mod_cast complementary_quotients hk htotal
  constructor <;> intro hh <;> linarith

#print axioms complement_round_iff
end
end HalfCuts
