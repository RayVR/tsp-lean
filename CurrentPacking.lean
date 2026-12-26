import CyclicCurrent

/-!
# A vector of bounded cost on each edge

Charge each edge its positive excess across the previous coordinates.
The next current has nonpositive total excess at these prices.
The sum of squared positive excesses grows at most linearly.
Clear every edge above the allowed margin. Mark its two ends.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

private theorem step_charge (x y L : ℝ) (hl : -L ≤ y) (hh : y ≤ L) :
    max (x+y) 0 ^ 2 ≤ max x 0 ^ 2 + 2 * y * max x 0 + L^2 := by
  have hy : y^2 ≤ L^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ L+y by linarith)]
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left hx]
    rcases le_total 0 (x+y) with hp|hp
    · rw [max_eq_left hp]
      linarith
    rw [max_eq_right hp]
    linarith [sq_nonneg (x+y)]
  rw [max_eq_right hx]
  rcases le_total 0 (x+y) with hp|hp
  · rw [max_eq_left hp]
    nlinarith
  rw [max_eq_right hp]
  nlinarith

variable {d k s : ℕ} {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [NeZero (2*s)] {g : E → V × V}

private def charge (d : ℕ) (a : ZMod (2*s)) : ℝ := 3 * d * (copies a : ℝ) - 4

omit [NeZero (2*s)] in
private theorem charge_range (hd : 0 < d) (a : ZMod (2*s)) :
    -(6 * (d:ℝ)) ≤ charge d a ∧ charge d a ≤ 6*d := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold charge copies
  split_ifs <;> push_cast <;> constructor <;> linarith

private theorem charge_reply (r : V) (hc : Connected g univ) (hd : 0 < d)
    (ht : TourBudget g r (fun _ => 4/3 * (1/d))) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ z : E → ZMod (2*s), (∀ v, v ≠ r → current g z v = 2) ∧ ∑ e, charge d (z e) * w e ≤ 0 := by
  obtain ⟨z,hz,hp⟩ := current_of_tours (s := s) r hc (fun _ => by positivity) ht w hw
  refine ⟨z,hz,?_⟩
  rw [← mul_sum] at hp
  simp only [charge,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,sub_nonpos]
  field_simp at hp
  rw [← mul_assoc,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hp

/-- Select each current against the positive excess of the previous rows. -/
private theorem square_charges (r : V) (hc : Connected g univ) (hd : 0 < d)
    (ht : TourBudget g r (fun _ => 4/3 * (1/d))) (k : ℕ) :
    ∃ z : Fin k → E → ZMod (2*s), (∀ i v, v ≠ r → current g (z i) v = 2) ∧
      (∑ e, max (∑ i, charge d (z i e)) 0 ^ 2) ≤ k * Fintype.card E * (6*(d:ℝ))^2 := by
  induction k with
  | zero => exact ⟨fun _ _ => 0,fun i => Fin.elim0 i,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz,hp⟩ := ih
    let t (e) := ∑ i, charge d (z i e)
    obtain ⟨a,ha,he⟩ := charge_reply (s := s) r hc hd ht (fun e => max (t e) 0)
      (fun _ => le_max_right _ _)
    refine ⟨Fin.cons a z,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ha
      | succ j => simpa using hz j
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have h (e) (_ : e ∈ univ) :=
      step_charge (t e) (charge d (a e)) _ (charge_range hd _).1 (charge_range hd _).2
    simp only [add_comm (charge d (a _))]
    refine (sum_le_sum h).trans ?_
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul, Nat.cast_add,Nat.cast_one,
      mul_assoc,← mul_sum]
    unfold t at *
    linarith only [he,hp]

private theorem count_large {L k : ℕ} (t : E → ℝ) (hL : 0 < L) (hk : 0 < k)
    (h : (∑ e, max (t e) 0 ^ 2) ≤ (k:ℝ) * Fintype.card E * (6*(d:ℝ))^2) :
    (univ.filter fun e => (k:ℝ) < L * t e).card * k ≤
      L^2 * Fintype.card E * (6*d)^2 := by
  let S := univ.filter fun e => (k:ℝ) < L * t e
  have hl : (0:ℝ) < L := by positivity
  have he (e) (he : e ∈ S) : (k:ℝ)^2 ≤ (L:ℝ)^2 * max (t e) 0 ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((mem_filter.mp he).2.le.trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hl.le)) _
  have hi : (S.card:ℝ) * (k:ℝ)^2 ≤
      (L:ℝ)^2 * ((k:ℝ) * Fintype.card E * (6*(d:ℝ))^2) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum he).trans
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans h
  have hf : (S.card:ℝ) * k ≤ (L:ℝ)^2 * Fintype.card E * (6*(d:ℝ))^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < k)
    linarith only [hi]
  exact_mod_cast hf

/-- One set of exceptional vertices for every coordinate. Each edge
has a hard bound on the sum of the copy counts. -/
def CurrentPacking (g : E → V × V) (s d L k : ℕ) : Prop :=
  ∃ (B : Finset V) (z : Fin k → E → ZMod (2*s)), L * B.card ≤ Fintype.card V ∧
    (∀ i v, v ∉ B → current g (z i) v = 2) ∧
    ∀ e, L * (3*d * ∑ i, copies (z i e)) ≤ (4*L+1) * k

omit [NeZero (2*s)] in
private theorem pack_edges {L : ℕ}
    (z : Fin k → E → ZMod (2*s))
    (T : Finset E) (ht : ∀ e ∉ T, (L:ℝ) * ∑ i, charge d (z i e) ≤ k)
    (r : V) (hz : ∀ i v, v ≠ r → current g (z i) v = 2)
    (hb : L * (1 + 2 * T.card) ≤ Fintype.card V) :
    CurrentPacking g s d L k := by
  classical
  let A := T.image (fun e => (g e).1)
  let C := T.image (fun e => (g e).2)
  let B := insert r (A ∪ C)
  let y (i : Fin k) (e : E) := if e ∈ T then 0 else z i e
  refine ⟨B,y,?_,?_,?_⟩
  · apply le_trans _ hb
    apply Nat.mul_le_mul_left
    have h₁ : A.card ≤ T.card := card_image_le
    have h₂ : C.card ≤ T.card := card_image_le
    unfold B
    have := card_insert_le r (A ∪ C)
    have := card_union_le A C
    omega
  · intro i v hv
    simp only [B,mem_insert,mem_union,not_or] at hv
    rw [← hz i v hv.1,current,current]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ T
    · have h₁ : (g e).1 ≠ v := fun h => hv.2.1 (mem_image.mpr ⟨e,he,h⟩)
      have h₂ : (g e).2 ≠ v := fun h => hv.2.2 (mem_image.mpr ⟨e,he,h⟩)
      simp [h₁,h₂]
    simp [y,he]
  · intro e
    by_cases he : e ∈ T
    · simp [y,he,copies]
    simp only [y,he,if_false]
    have h := ht e he
    simp only [charge,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul] at h
    have h' : (L:ℝ) * (3*d * ∑ i, (copies (z i e) : ℝ)) ≤ (4*L+1) * (k:ℝ) := by
      linarith only [h]
    exact_mod_cast h'

/-- A common exceptional set and a bounded vector length suffice.
The factor L controls both the exceptional fraction and the margin in each edge capacity. -/
theorem pack_of_tours (L : ℕ) (hL : 0 < L) (hv : 2*L ≤ Fintype.card V)
    (r : V) (hc : Connected g univ) (hd : 0 < d)
    (hr : Fintype.card E = d * Fintype.card V)
    (ht : TourBudget g r (fun _ => 4/3 * (1/d))) (s : ℕ) [NeZero (2*s)] :
    CurrentPacking g s d L (4 * L^3 * d * (6*d)^2) := by
  classical
  let k := 4 * L^3 * d * (6*d)^2
  obtain ⟨z,hz,hp⟩ := square_charges (s := s) r hc hd ht k
  let t (e) := ∑ i, charge d (z i e)
  let T := univ.filter fun e => (k:ℝ) < L * t e
  have hcount := count_large t hL (show 0 < k by unfold k; positivity) hp
  have hb : 4*L*T.card ≤ Fintype.card V := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < L^2*d*(6*d)^2)
    calc
      _ = T.card * k := by unfold k; ring
      _ ≤ L^2*Fintype.card E*(6*d)^2 := hcount
      _ = _ := by rw [hr]; ring
  apply pack_edges z T _ r hz
  · linarith only [hb,hv]
  intro e he
  exact le_of_not_gt fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)

#print axioms pack_of_tours

end
end RailBridge.Residues
