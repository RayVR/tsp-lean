import WireSlots
import WireCorner

/-!
# Copies in the initial network

Each vertex in the smaller network has a distinguished copy at its anchor.
The total distance to all copies depends linearly on the depth, after division by the power of the width.
-/

namespace DirectedGap

open Finset

noncomputable section

variable {r d : ℕ} [NeZero r]

private def leafIndex : (Unit ⊕ Bool) × Fin d → ℕ
  | (.inl _,j) => j.val
  | (.inr false,j) => d + j.val
  | (.inr true,j) => 2*d + j.val

private theorem leaf_lt (z : (Unit ⊕ Bool) × Fin d) : leafIndex z < 3*d := by
  rcases z with ⟨(_|(_|_)),j⟩ <;> simp [leafIndex] <;> omega

private theorem leaf_inj : Function.Injective (leafIndex (d := d)) := by
  rintro ⟨(_|(_|_)),j⟩ ⟨(_|(_|_)),l⟩ h <;> simp [leafIndex] at h ⊢ <;> omega

variable [NeZero d]

private theorem leaf_slots (hd : 3*d ≤ r)
    (c : Ends (Inside r 0) → Ends (Inside r 0) → ℝ)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (he : ∀ e, c (wiring r 0 e).1 (wiring r 0 e).2 ≤ (weight r 0 e : ℝ)) :
    ∃ Q : (Unit ⊕ Bool) × Fin d ↪ Ends (Inside r 0),
      (∀ u, Q (.inl u,0) = .inl false) ∧
      (∑ x, ∑ j, (c (Q (x,j)) (.inl false) + c (.inl false) (Q (x,j)))) ≤ 18*(d:ℝ)^2 := by
  let f (z : (Unit ⊕ Bool) × Fin d) : Fin r := ⟨leafIndex z,(leaf_lt z).trans_le hd⟩
  let q (z : (Unit ⊕ Bool) × Fin d) : Ends (Inside r 0) :=
    if leafIndex z = 0 then .inl false else .inr (f z)
  have hinj : Function.Injective q := by
    intro x y h
    apply leaf_inj
    simp only [q] at h
    split_ifs at h with hx hy
    · exact hx.trans hy.symm
    · exact congrArg Fin.val (show f x = f y from Sum.inr.inj h)
  refine ⟨⟨q,hinj⟩,fun u => by simp [q,leafIndex],?_⟩
  have hprice (z) : c (q z) (.inl false) + c (.inl false) (q z) ≤ 6*(d:ℝ) := by
    dsimp only [q]
    split
    · rw [h0,zero_add]
      positivity
    · rw [add_comm]
      refine (leaf_near c h0 htri he (f z)).trans ?_
      have hle : ((f z).val:ℝ)+1 ≤ 3*d := by
        exact_mod_cast (show (f z).val+1 ≤ 3*d from leaf_lt z)
      linarith
  refine (sum_le_sum fun x _ => sum_le_sum fun j _ => hprice (x,j)).trans ?_
  simp [Fintype.card_sum]
  ring_nf
  exact le_rfl

private def center (r k : ℕ) : Ends (Inside r k) ⊕ Bool → Ends (Inside r (k+1)) :=
  Sum.elim (anchor r k) Sum.inl

private theorem slots (hr : 6 ≤ r) (hd : 3*d ≤ r) (k : ℕ)
    (c : Ends (Inside r (k+1)) → Ends (Inside r (k+1)) → ℝ)
    (h0 : ∀ u, c u u = 0) (hc : ∀ u v, 0 ≤ c u v)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (he : ∀ e, c (wiring r (k+1) e).1 (wiring r (k+1) e).2 ≤ (weight r (k+1) e : ℝ)) :
    ∃ P : (Ends (Inside r k) ⊕ Bool) × Fin d ↪ Ends (Inside r (k+1)),
      (∀ v, P (.inl v,0) = center r k (.inl v)) ∧
      (∑ x, ∑ j, (c (P (x,j)) (center r k x) + c (center r k x) (P (x,j)))) ≤
        (18*(d:ℝ)^2+16*((k:ℝ)+1)*d)*(r:ℝ)^(k+1) := by
  induction k with
  | zero =>
    rw [show (18*(d:ℝ)^2+16*(((0:ℕ):ℝ)+1)*d)*(r:ℝ)^(0+1) =
      (r:ℝ)*(18*(d:ℝ)^2) + 4*d*(4*(r:ℝ)^(0+1)) by push_cast; ring]
    refine Slots.extend (Equiv.prodUnique (Fin r) Unit).symm border (border_injective hr)
      (fun _ => .inl false) (center r 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      c h0 hc htri (by positivity) (fun b _ => wire_corner hr 0 c h0 htri he b false) ?_
    intro i
    exact leaf_slots hd (fun u v => c (.inr (i,u)) (.inr (i,v))) (fun _ => h0 _)
      (fun _ _ _ => htri _ _ _) (fun f => he (.inr (i,f)))
  | succ k ih =>
    rw [show (18*(d:ℝ)^2+16*(((k+1:ℕ):ℝ)+1)*d)*(r:ℝ)^(k+1+1) =
      (r:ℝ)*((18*(d:ℝ)^2+16*((k:ℝ)+1)*d)*(r:ℝ)^(k+1)) +
        4*d*(4*(r:ℝ)^(k+1+1)) by push_cast; ring]
    refine Slots.extend (Equiv.refl (Children r (Inside r k))) border (border_injective hr)
      (center r k) (center r (k+1)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      c h0 hc htri (by positivity) (wire_corner hr _ c h0 htri he) ?_
    intro i
    exact ih (fun u v => c (.inr (i,u)) (.inr (i,v))) (fun _ => h0 _) (fun _ _ => hc _ _)
      (fun _ _ _ => htri _ _ _) (fun f => he (.inr (i,f)))

/-- All copies are distinct. The first copy of each city is the anchor of that city. -/
theorem wire_packing (hr : 6 ≤ r) (hd : 3*d ≤ r) (k : ℕ)
    (c : Vertex r (k+1) → Vertex r (k+1) → ℝ)
    (h0 : ∀ u, c u u = 0) (hc : ∀ u v, 0 ≤ c u v)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (he : ∀ e, c (network r (k+1) e).1 (network r (k+1) e).2 ≤ (length r (k+1) e : ℝ)) :
    ∃ P : Vertex r k × Fin d ↪ Vertex r (k+1),
      (∀ v, P (v,0) = cityAnchor r k v) ∧
      (∑ v, ∑ j, (c (P (v,j)) (cityAnchor r k v) + c (cityAnchor r k v) (P (v,j)))) ≤
        (18*(d:ℝ)^2+16*((k:ℝ)+1)*d)*(r:ℝ)^(k+2) := by
  have hchild (i : Fin r) :=
    slots hr hd k (fun u v => c (i,u) (i,v)) (fun _ => h0 _) (fun _ _ => hc _ _)
      (fun _ _ _ => htri _ _ _) (fun f => he (.inr (i,f)))
  choose Q hQ hsum using hchild
  let p (z : Vertex r k × Fin d) : Vertex r (k+1) :=
    (z.1.1,Q z.1.1 (.inl z.1.2,z.2))
  have hinj : Function.Injective p := by
    rintro ⟨⟨i,u⟩,j⟩ ⟨⟨l,v⟩,t⟩ h
    obtain ⟨rfl,h'⟩ := Prod.mk.inj h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((Q _).injective h')
    exact Prod.ext (Prod.ext rfl (Sum.inl.inj h₁)) h₂
  refine ⟨⟨p,hinj⟩,fun v => Prod.ext rfl (hQ _ _),?_⟩
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (s := univ) (g := fun _ : Fin r =>
    (18*(d:ℝ)^2+16*((k:ℝ)+1)*d)*(r:ℝ)^(k+1)) ?_).trans ?_
  · intro i _
    have h := hsum i
    rw [Fintype.sum_sum_type] at h
    refine (le_add_of_nonneg_right ?_).trans h
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (hc _ _) (hc _ _)
  · simp
    ring_nf
    exact le_rfl

#print axioms wire_packing

end
end DirectedGap
