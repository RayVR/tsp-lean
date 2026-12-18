import FirstClosure
import RankOneBackward

/-!
# A priced split obstruction
-/

namespace HalfCuts

open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem priced_depth_sum (L : List (Finset V)) :
    ∑ v : V, depth (↑L) v = (L.map Finset.card).sum := by
  induction L with
  | nil => simp [depth]
  | cons S L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [show (∑ v : V, depth (↑(S :: L)) v) = S.card + ∑ v : V, depth (↑L) v by
        simp [depth, sum_add_distrib]]
      omega

/-- A strict integer price bound gives a deficient priced split cover. -/
theorem priced_obstruction (hn : 3 ≤ Fintype.card V) (C : V → V → ℕ) (B : ℕ)
    (hs : ∀ a b, C a b = C b a)
    (hp : ∀ x : V → V → ℝ, SubtourFeasible x →
      (B : ℝ) < objective (fun a b => (C a b : ℝ)) x) :
    ∃ M : Multiset (Finset V), ∃ b : V → ℕ, ∃ k : ℕ,
      0 < k ∧
      (∀ S ∈ M, S.Nonempty ∧ S ≠ univ) ∧
      (∑ i, b i) + k * B < M.card ∧
      ∀ i j, lengthSum M i j ≤ b i + b j + 2 * k * C i j := by
  let cost : V × V → ℝ := fun e => -(C e.1 e.2 : ℝ)
  have hu (z : V × V → ℝ) (hz : ∀ e, 0 ≤ z e)
      (hr : ∀ i, ∑ e, rowEntry i e * z e ≤ rowLimit i) :
      ∑ e, cost e * z e < -(B : ℝ) := by
    have hx : SubtourFeasible (edgeMass z) := (rows_iff hn hz).mp hr
    have hpos := hp (edgeMass z) hx
    rw [edgeMass_cost (fun i j => (C i j : ℝ))
      (fun a b => by simpa using congrArg Nat.cast (hs a b)) z] at hpos
    dsimp [cost]
    have heq : (∑ e, -(C e.1 e.2 : ℝ) * z e) =
        -∑ e, (C e.1 e.2 : ℝ) * z e := by
      rw [← Finset.sum_neg_distrib]
      exact sum_congr rfl fun e _ => by ring
    rw [heq]
    linarith
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let r : V := Classical.choice inferInstance
  let l := (univ.erase r).toList
  have htour : TSPRealTours.IsTour r l := by
    refine ⟨Finset.nodup_toList _, by simp [l], ?_⟩
    intro v
    by_cases hvr : v = r
    · exact Or.inl hvr
    · exact Or.inr (by simp [l, hvr])
  obtain ⟨x, hx, _, _⟩ := CutObjectives.tour_point htour
  obtain ⟨k, y, hk, he, ht⟩ := strict_dual rowEntry rowLimit cost (-(B : ℝ))
    (rows_point hx hn) rows_bounded hu
  obtain ⟨L, hL, hcount⟩ := row_list (fun S => y (.inr S))
  let t := y (.inl false) - y (.inl true)
  have htpos : y (.inl true) < y (.inl false) := by
    by_contra hnot
    rw [Fintype.sum_sum_type, Fintype.sum_bool] at ht
    simp only [rowLimit, mul_neg] at ht
    have hcuts : 0 ≤ ∑ S : {S : Finset V // S.Nonempty ∧ S ≠ univ},
        (y (.inr S) : ℝ) * ((S.val.card : ℝ) - 1) := by
      exact sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.mpr (by exact_mod_cast card_pos.mpr S.property.1))
    have hnpos : (0 : ℝ) < Fintype.card V := by positivity
    have hy : (y (.inl false) : ℝ) ≤ y (.inl true) := by
      exact_mod_cast Nat.le_of_not_gt hnot
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    nlinarith
  have htdef : t + y (.inl true) = y (.inl false) := by
    dsimp [t]
    omega
  let q : V → ℕ := fun a => t - depth (↑L) a
  obtain ⟨M, hM, hlen, hcard⟩ := add_singletons hn (↑L) (by simpa using hL) q
  let b : V → ℕ := fun a => depth (↑L) a + q a - t
  refine ⟨M, b, k, hk, hM, ?_, ?_⟩
  · have hmap_aux (K : List (Finset V)) (hK : ∀ S ∈ K, S.Nonempty) :
        (K.map Finset.card).sum = (K.map fun S => S.card - 1).sum + K.length := by
      induction K with
      | nil => simp
      | cons S K ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hs : 1 ≤ S.card := card_pos.mpr (hK S (by simp))
          have hi := ih (fun T hT => hK T (by simp [hT]))
          omega
    have hmap := hmap_aux L (fun S hS => (hL S hS).1)
    have hrow :
        (Fintype.card V : ℝ) * (y (.inl true) : ℝ) -
          (Fintype.card V : ℝ) * (y (.inl false) : ℝ) +
          (((L.map fun S => S.card - 1).sum : ℕ) : ℝ) +
          (k : ℝ) * B < 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool] at ht
      simp only [rowLimit, mul_neg] at ht
      have hc := hcount (fun S => S.card - 1)
      have hcuts : (∑ S : {S : Finset V // S.Nonempty ∧ S ≠ univ},
          (y (.inr S) : ℝ) * ((S.val.card : ℝ) - 1)) =
          (((L.map fun S => S.card - 1).sum : ℕ) : ℝ) := by
        calc
          _ = ∑ S, (y (.inr S) : ℝ) * ((S.val.card - 1 : ℕ) : ℝ) := by
            apply sum_congr rfl
            intro S _
            rw [Nat.cast_sub (card_pos.mpr S.property.1), Nat.cast_one]
          _ = _ := hc.symm
      rw [hcuts] at ht
      norm_num at ht ⊢
      nlinarith
    have hle (a : V) : t ≤ depth (↑L) a + q a := by
      dsimp [q]
      omega
    have hbcast : (∑ a, (b a : ℝ)) =
        (∑ a, ((depth (↑L) a + q a : ℕ) : ℝ)) -
          (Fintype.card V : ℝ) * t := by
      calc
        _ = ∑ a, (((depth (↑L) a + q a : ℕ) : ℝ) - (t : ℝ)) := by
          apply sum_congr rfl
          intro a _
          dsimp [b]
          rw [Nat.cast_sub (hle a)]
        _ = _ := by
          rw [Finset.sum_sub_distrib]
          simp only [sum_const, card_univ, nsmul_eq_mul]
    have htcast : (t : ℝ) + (y (.inl true) : ℝ) = y (.inl false) := by
      exact_mod_cast htdef
    have hcards : ((L.map Finset.card).sum : ℝ) + (k : ℝ) * B <
        (L.length : ℝ) + (Fintype.card V : ℝ) * t := by
      have hmcast : ((L.map Finset.card).sum : ℝ) =
          (((L.map fun S => S.card - 1).sum : ℕ) : ℝ) + L.length := by
        exact_mod_cast hmap
      rw [hmcast]
      nlinarith
    apply_mod_cast (show (∑ a, (b a : ℝ)) + (k * B : ℕ) < (M.card : ℝ) by
      rw [hbcast]
      have hd := priced_depth_sum L
      have hdcast : (∑ v : V, (depth (↑L) v : ℝ)) =
          ((L.map Finset.card).sum : ℝ) := by
        exact_mod_cast hd
      have hmc : (M.card : ℝ) = L.length + ∑ a, (q a : ℝ) := by
        rw [hcard]
        norm_num
      rw [hmc]
      simp only [Nat.cast_add, Nat.cast_mul, sum_add_distrib]
      rw [hdcast]
      nlinarith)
  · intro a v
    by_cases hav : a = v
    · subst v
      simp [lengthSum, across]
    have hedge := he (a, v)
    rw [Fintype.sum_sum_type, Fintype.sum_bool] at hedge
    simp only [rowEntry, cost] at hedge
    have hc := hcount (fun S => inside S a v)
    rw [← hc] at hedge
    have hins : t < (L.map fun S => inside S a v).sum + k * C a v := by
      have htcast : (t : ℝ) + (y (.inl true) : ℝ) = y (.inl false) := by
        exact_mod_cast htdef
      have hr : (t : ℝ) <
          ((L.map fun S => inside S a v).sum : ℝ) + (k : ℝ) * C a v := by
        norm_num at hedge
        have htc : ((L.map fun S => inside S a v).sum : ℝ) =
            (L.map (Nat.cast ∘ fun S => inside S a v)).sum := by norm_num
        linarith
      exact_mod_cast hr
    have hdepth (u : V) : depth (↑L) u + q u = max (depth (↑L) u) t := by
      dsimp [q]
      omega
    have hid := length_depth L a v
    rw [hlen a v hav]
    dsimp [b]
    have ha := hdepth a
    have hv := hdepth v
    simp only [Nat.mul_assoc]
    omega

/-- A positive minimum gives a deficit on the edges of cost zero. -/
theorem support_obstruction (hn : 3 ≤ Fintype.card V) (f : V → V → ℕ)
    (hs : ∀ a b, f a b = f b a)
    (hp : ∀ x : V → V → ℝ, SubtourFeasible x →
      0 < objective (fun i j => (f i j : ℝ)) x) :
    ∃ M : Multiset (Finset V), ∃ b : V → ℕ,
      (∀ S ∈ M, S.Nonempty ∧ S ≠ univ) ∧
      ∑ i, b i < M.card ∧
      ∀ a b' : V, f a b' = 0 → lengthSum M a b' ≤ b a + b b' := by
  obtain ⟨M,b,k,_,hm,hlt,he⟩ := priced_obstruction hn f 0 hs (by simpa using hp)
  exact ⟨M,b,hm,by simpa using hlt,fun i j hij => by simpa [hij] using he i j⟩

#print axioms priced_obstruction
#print axioms support_obstruction

end
end HalfCuts
