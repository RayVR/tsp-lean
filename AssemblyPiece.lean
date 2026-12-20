import AssemblyParity
import AssemblyJoin
import PortSigned

/-!
# Assembly of two-port pieces

Each child has a base price for its odd response.
The difference between the two prices gives the signed fee at its label.
-/

namespace RailBridge.TwoPort
open Finset
variable {I : Type} {V E : I → Type}
  {R : Equiv.Perm (Option I × Bool)} {g : ∀ i, E i → V i × V i}
  {a : ∀ i, Bool → V i}

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]

omit [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] in
private lemma assembly_price {B H : Finset (Option I × Bool)} {C J' : ∀ i, Finset (E i)}
    {D : Finset (Option I)} (w : Arcs E → ℝ) (u : ℝ) (c : I → Bool → ℝ)
    (hJ : ∀ i, ∑ e ∈ J' i, w (.inr ⟨i, e⟩) = c i (decide (some i ∈ D)))
    (hbound : ∀ i, 2 * (c i true + 2 * c i false) ≤ ∑ e ∈ C i, w (.inr ⟨i, e⟩))
    (hprice : (∑ p ∈ H, w (.inl p)) +
        (∑ x ∈ D, match x with | none => u | some i => c i true - c i false) ≤
      (∑ p ∈ B, w (.inl p)) / 6 +
        (∑ x : Option I, match x with | none => u | some i => c i true - c i false) / 3) :
    (∑ e ∈ combined H J', w e) + (if decide (none ∈ D) then u else 0) ≤
      (∑ e ∈ combined B C, w e) / 6 + u / 3 := by
  rw [combined_sum H J' w, combined_sum B C w]
  have hD : (∑ x ∈ D, match x with | none => u | some i => c i true - c i false) =
      (if none ∈ D then u else 0) + ∑ i, if some i ∈ D then c i true - c i false else 0 := by
    rw [← univ_inter D, ← sum_ite_mem, Fintype.sum_option]
    simp
  have hall : (∑ x : Option I, match x with | none => u | some i => c i true - c i false) =
      u + ((∑ i, c i true) - ∑ i, c i false) := by
    rw [Fintype.sum_option, sum_sub_distrib]
  have hchild : (∑ i, ∑ e ∈ J' i, w (.inr ⟨i, e⟩)) =
      (∑ i, c i false) + ∑ i, if some i ∈ D then c i true - c i false else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hJ i]
    split_ifs with hi
    · simp [hi]
    · simp [hi]
  have hC : 2 * ((∑ i, c i true) + 2 * ∑ i, c i false) ≤ ∑ i, ∑ e ∈ C i, w (.inr ⟨i, e⟩) := by
    calc
      2 * ((∑ i, c i true) + 2 * ∑ i, c i false)
          = ∑ i, 2 * (c i true + 2 * c i false) := by
            simp only [mul_add, mul_sum, sum_add_distrib]
      _ ≤ ∑ i, ∑ e ∈ C i, w (.inr ⟨i, e⟩) := sum_le_sum fun i _ => hbound i
  rw [hD, hall] at hprice
  simp only [decide_eq_true_eq]
  linarith

theorem assembly_piece {B : Finset (Option I × Bool)} {C : ∀ i, Finset (E i)}
    (hp : OpenPrices R none B) (hc : ∀ i, Piece (g i) (a i) (C i)) :
    Piece (assembly R g a) Sum.inl (combined B C) := by
  refine (piece_iff_signed (assembly_even R a (fun i => (hc i).even))).mpr fun w hw u => ?_
  choose T J hresp hbound using fun i =>
    (hc i).price (fun e => w (.inr ⟨i, e⟩)) (fun e => hw (.inr ⟨i, e⟩))
  let c : I → Bool → ℝ := fun i t => ∑ e ∈ J i t, w (.inr ⟨i, e⟩)
  let fee : Option I → ℝ := fun x => match x with
    | none => u
    | some i => c i true - c i false
  obtain ⟨D, S, H, ho, hprice⟩ := hp (fun p => w (.inl p)) (fun p => hw (.inl p)) fee
  let T' : ∀ i, Finset (E i) := fun i => T i (decide (some i ∈ D))
  let J' : ∀ i, Finset (E i) := fun i => J i (decide (some i ∈ D))
  have ht : ∀ i, Response (g i) (a i) (decide (some i ∈ D)) (T' i) (J' i) :=
    fun i => hresp i (decide (some i ∈ D))
  have hconn := assembly_connected ho ht
  refine ⟨decide (none ∈ D), combined S T', combined H J',
    ⟨hconn.1, hconn.2, assembly_parity ho ht⟩, ?_⟩
  exact assembly_price w u c (fun _ => rfl) hbound hprice

#print axioms assembly_piece

end RailBridge.TwoPort
