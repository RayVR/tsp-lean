import TourAmplification.Bridge

/-!
# Two links across a cut of mass one

Each link has mass one half. A cut that separates the two ports
leaves a lower bound of three halves inside the side.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section


variable {U V E F : Type} [Fintype E] [Fintype F]
    {g : E → U × U} {h : F → V × V} {s : U} {t : V}
    {a : Bool → U} {b : Bool → V}
    {x w : E → ℝ} {y z : F → ℝ} {d : ℕ} {L R : ℝ}

/-- One terminal stays on the side. Two ports meet the other side.
They can coincide. The parity condition includes a half edge between them. -/
structure Side (d : ℕ) (g : E → U × U) (x w : E → ℝ)
    (s : U) (a : Bool → U) (L : ℝ) : Prop where
  distinct : ∀ e, (g e).1 ≠ (g e).2
  pos : ∀ e, 0 ≤ x e
  cost : ∀ e, 0 ≤ w e
  scale : ∀ e, ∃ k : ℕ, (d : ℝ) * x e = k
  parity : ∀ f, ∃ k : ℕ, Even k ∧
    (d : ℝ) * (mass g x f + if f (a false) = f (a true) then 0 else 1/2) = k
  value : (∑ e, x e * w e) = L
  cuts : ∀ f : U → Bool, Nonconstant f →
    (if f (a false) = f (a true) then (if f s = f (a false) then 2 else 1) else 3/2) ≤ mass g x f

def stitch (g : E → U × U) (h : F → V × V) (a : Bool → U) (b : Bool → V) :
    E ⊕ F ⊕ Bool → (U ⊕ V) × (U ⊕ V)
  | .inl e => (.inl (g e).1, .inl (g e).2)
  | .inr (.inl f) => (.inr (h f).1, .inr (h f).2)
  | .inr (.inr i) => (.inl (a i), .inr (b i))

def patch {A : Type} (x : E → A) (y : F → A) (c : Bool → A) : E ⊕ F ⊕ Bool → A :=
  Sum.elim x (Sum.elim y c)

theorem mass_stitch (u : U → Bool) (v : V → Bool) :
    mass (stitch g h a b) (patch x y fun _ => 1/2) (Sum.elim u v) =
      mass g x u + mass h y v + (if u (a false) = v (b false) then 0 else 1/2) +
        if u (a true) = v (b true) then 0 else 1/2 := by
  simp only [mass,Fintype.sum_sum_type,Fintype.sum_bool,stitch,patch,Sum.elim_inl,Sum.elim_inr,
    ne_eq,ite_not]
  ring

private theorem step_between (i j k l : Bool) :
    let p : ℝ := (if i = j then 0 else 1/2) + (if k = l then 0 else 1/2)
    let q : ℝ := (if i = k then 0 else 1/2) + (if j = l then 0 else 1/2)
    p = q ∨ p = q + 1 ∨ q = p + 1 := by
  cases i <;> cases j <;> cases k <;> cases l <;> norm_num

private theorem shift_parity (hd : Even d) {p q : ℝ} (hq : 0 ≤ q)
    (h : ∃ k : ℕ, Even k ∧ (d : ℝ) * p = k)
    (he : p = q ∨ p = q + 1 ∨ q = p + 1) :
    ∃ k : ℕ, Even k ∧ (d : ℝ) * q = k := by
  obtain ⟨k,hk,heq⟩ := h
  rcases he with e | e | e
  · exact ⟨k,hk,e ▸ heq⟩
  · have ha : (d : ℝ) * q + d = k := by rw [e,mul_add,mul_one] at heq; exact heq
    have hl : d ≤ k := by
      exact_mod_cast (show (d : ℝ) ≤ k by linarith [mul_nonneg (Nat.cast_nonneg d) hq])
    refine ⟨k-d,by rw [Nat.even_iff] at hk hd ⊢; omega,?_⟩
    rw [Nat.cast_sub hl]
    linarith
  exact ⟨k+d,hk.add hd,by rw [e,mul_add,mul_one,heq,Nat.cast_add]⟩

theorem elim_restrict {A : Type} (f : U ⊕ V → A) :
    Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by
  funext i
  cases i <;> rfl

theorem Side.stitch_data (hl : Side d g x w s a L) (hr : Side d h y z t b R)
    (hd : Even d) {c : Bool → ℝ} (hc : ∀ i, 0 ≤ c i) :
    Data d (stitch g h a b) (patch x y fun _ => 1/2) (patch w z c)
      (L + R + (c false + c true)/2) := by
  constructor
  · rintro (e|e|i)
    · simpa [stitch] using hl.distinct e
    · simpa [stitch] using hr.distinct e
    · simp [stitch]
  · rintro (e|e|i)
    · exact hl.pos e
    · exact hr.pos e
    · change (0 : ℝ) ≤ 1/2
      norm_num
  · rintro (e|e|i)
    · exact hl.cost e
    · exact hr.cost e
    · exact hc i
  · rintro (e|e|i)
    · exact hl.scale e
    · exact hr.scale e
    · obtain ⟨k,hk⟩ := hd
      exact ⟨k,by change (d : ℝ) * (1/2) = k; rw [hk,Nat.cast_add]; ring⟩
  · intro f
    rw [← elim_restrict f,mass_stitch]
    have ht := add_scale (hl.parity (f ∘ Sum.inl)) (hr.parity (f ∘ Sum.inr))
    apply shift_parity hd _ ht
    · rcases step_between (f (.inl (a false))) (f (.inl (a true)))
        (f (.inr (b false))) (f (.inr (b true))) with H|H|H
      · left; simp only [Function.comp_apply]; linarith
      · right; left; simp only [Function.comp_apply]; linarith
      · right; right; simp only [Function.comp_apply]; linarith
    · have hu : 0 ≤ mass g x (f ∘ Sum.inl) :=
        sum_nonneg fun e _ => by split <;> [exact hl.pos e; exact le_rfl]
      have hv : 0 ≤ mass h y (f ∘ Sum.inr) :=
        sum_nonneg fun e _ => by split <;> [exact hr.pos e; exact le_rfl]
      split_ifs <;> linarith
  · simp only [Fintype.sum_sum_type,Fintype.sum_bool,patch,Sum.elim_inl,Sum.elim_inr,
      hl.value,hr.value]
    ring

private theorem one_side (i j k l : Bool) :
    ((if i = l then 2 else 1) : ℝ) ≤
      (if j = k then (if i = j then 2 else 1) else 3/2) +
      (if j = l then 0 else 1/2) + (if k = l then 0 else 1/2) := by
  cases i <;> cases j <;> cases k <;> cases l <;> norm_num

private theorem left_const (u : U → Bool) (i : U) (hu : ¬ Nonconstant u) :
    u = fun _ => u i := by
  funext j
  exact not_not.mp (fun hn => hu ⟨j,i,hn⟩)

theorem Side.stitch_cuts (hl : Side d g x w s a L) (hr : Side d h y z t b R)
    (f : U ⊕ V → Bool) (hf : Nonconstant f) :
    (if f (.inl s) = f (.inr t) then 2 else 1) ≤
      mass (stitch g h a b) (patch x y fun _ => 1/2) f := by
  let u := f ∘ Sum.inl
  let v := f ∘ Sum.inr
  rw [← elim_restrict f,mass_stitch]
  change (if u s = v t then 2 else 1) ≤ mass g x u + mass h y v +
    (if u (a false) = v (b false) then 0 else 1/2) + if u (a true) = v (b true) then 0 else 1/2
  by_cases hu : Nonconstant u
  · have h1 := hl.cuts u hu
    by_cases hv : Nonconstant v
    · have h2 := hr.cuts v hv
      have h3 : 1 ≤ mass g x u := by split_ifs at h1 <;> linarith
      have h4 : 1 ≤ mass h y v := by split_ifs at h2 <;> linarith
      split_ifs <;> linarith only [h3,h4]
    rw [left_const v t hv,mass_const,add_zero]
    exact (one_side _ _ _ _).trans (add_le_add_right (add_le_add_right h1 _) _)
  by_cases hv : Nonconstant v
  · have h2 := hr.cuts v hv
    rw [left_const u s hu,mass_const,zero_add]
    simp only [eq_comm (a := u s)]
    exact (one_side _ _ _ _).trans (add_le_add_right (add_le_add_right h2 _) _)
  have hn : u s ≠ v t := by
    intro he
    have eq : f = (fun _ => v t) := by
      rw [← elim_restrict f]
      change Sum.elim u v = _
      rw [left_const u s hu,left_const v t hv,he]
      funext i
      cases i <;> rfl
    obtain ⟨i,j,hij⟩ := hf
    exact hij (by rw [eq])
  rw [left_const u s hu,left_const v t hv,mass_const,mass_const]
  norm_num [hn]

#print axioms Side.stitch_data
#print axioms Side.stitch_cuts

end
end TourAmplification
