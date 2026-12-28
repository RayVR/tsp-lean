import TourAmplification.Parents

/-!
# Only cuts of small capacity with fixed choices can have a shortfall

Use one copy of each of three possible edges at each index.
If a cut sees such an edge, its contribution of one suffices.
Otherwise it fixes all three choices and their common contribution to parity.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section


namespace Visits
variable {V E J : Type} [Fintype E] [Fintype J]
    {c : J → V} {g : E → V × V}
    {h : J → Fin 3 → V} {x w : E → ℝ} {s u : V}

private theorem charge (z : V ⊕ J → Bool) :
    mass (options g h) (Sum.elim x fun _ => 1) z =
      mass g x (z ∘ Sum.inl) +
      ∑ a : J × Fin 3, if z (.inr a.1) ≠ z (.inl (h a.1 a.2)) then (1:ℝ) else 0 := by
  simp [mass,options,Fintype.sum_sum_type]

private theorem quota_le (z : V ⊕ J → Bool) :
    (quota c s u z : ℝ) ≤ if z (.inl s) = z (.inl u) then 3 else 2 := by
  unfold quota
  split_ifs <;> norm_num

omit [Fintype E] in
private theorem fixed_parity (z : V ⊕ J → Bool)
    (he : ∀ j i, z (.inr j) = z (.inl (h j i))) :
    crossing (copies c) (fun _ => 1) z =
      crossing (fun j => (c j,h j 0)) (fun _ => 1) (z ∘ Sum.inl) := by
  exact sum_congr rfl fun j _ => by simp [copies,he j 0]

theorem threshold (hx : ∀ e, 0 ≤ x e)
    (hc : ∀ f, Nonconstant f → (if f s = f u then 2 else 1) ≤ mass g x f)
    (ht : Tests g x c h s u) (z : V ⊕ J → Bool) :
    (quota c s u z : ℝ) ≤ mass (options g h) (Sum.elim x fun _ => 1) z := by
  rw [charge]
  let f := z ∘ Sum.inl
  let d (a : J × Fin 3) : ℝ :=
    if z (.inr a.1) ≠ z (.inl (h a.1 a.2)) then 1 else 0
  have hd (a) : 0 ≤ d a := by unfold d; split <;> norm_num
  have hd0 : 0 ≤ ∑ a, d a := sum_nonneg fun a _ => hd a
  have hx0 : 0 ≤ mass g x f := sum_nonneg fun e _ => by split <;> [exact hx e; exact le_rfl]
  change (quota c s u z : ℝ) ≤ mass g x f + ∑ a, d a
  have hQ : (quota c s u z : ℝ) ≤ if f s = f u then 3 else 2 := quota_le _
  by_cases hn : Nonconstant f
  · by_cases hm : mass g x f < if f s = f u then 3 else 2
    · by_cases he : ∀ j i, z (.inr j) = z (.inl (h j i))
      · have hf : Fixed h f := fun j i => (he j i).symm.trans (he j 0)
        have hk := fixed_parity (c := c) z he
        have hh : crossing (copies c) (fun _ => 1) z % 2 = if f s = f u then 0 else 1 := by
          rw [hk]
          exact ht f hn hf hm
        have hl := hc f hn
        change (↑(if f s = f u then
            if crossing (copies c) (fun _ => 1) z % 2 = 0 then 0 else 3
          else if crossing (copies c) (fun _ => 1) z % 2 = 0 then 2 else 1 : ℕ) : ℝ) ≤ _
        split_ifs at hh hl ⊢ <;> norm_num at * <;> linarith
      push_neg at he
      obtain ⟨j,i,he⟩ := he
      have h1 : 1 ≤ ∑ a, d a := (show d (j,i) = 1 from if_pos he).ge.trans
        (single_le_sum (f := d) (fun a _ => hd a) (mem_univ _))
      have hl := hc f hn
      split_ifs at hl hQ <;> linarith
    exact hQ.trans ((le_of_not_gt hm).trans (le_add_of_nonneg_right hd0))
  have h0 (v) : f v = f s := not_not.mp fun he => hn ⟨v,s,he⟩
  have hs : z (.inl s) = z (.inl u) := (h0 u).symm
  unfold quota
  rw [if_pos hs]
  split
  · simpa only [Nat.cast_zero] using add_nonneg hx0 hd0
  rename_i hb
  obtain ⟨j,hj⟩ : ∃ j, z (.inl (c j)) ≠ z (.inr j) := by
    by_contra! ha
    simp [crossing,copies,ha] at hb
  have h3 : ∑ a, d a = ∑ j, ∑ i, d (j,i) := Fintype.sum_prod_type d
  have hf (i) : d (j,i) = 1 := by
    refine if_pos fun he => hj ?_
    exact (h0 _).trans ((h0 _).symm.trans he.symm)
  rw [h3]
  refine le_add_of_nonneg_of_le hx0 ?_
  refine le_trans ?_ (single_le_sum (f := fun j => ∑ i, d (j,i))
    (fun a _ => sum_nonneg fun i _ => hd (a,i)) (mem_univ j))
  norm_num [hf]

#print axioms threshold

end Visits
end
end TourAmplification
