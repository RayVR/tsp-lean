import PathReserve
import TripleParityJoin

/-!
# Divide the reserve after the initial rows are fixed

The first row has the prescribed pair. Add a subset of the
reserve to the second row for any even request on the pins.
All remaining reserve edges go to the third row.
-/

namespace CutParityLaw.Six

open Finset RailBridge PathPair
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Fin 4 → V} {p : Pattern}

/-- The same three initial sets and the same reserve work for every
request on the second row. The first row needs no correction. -/
structure Responds (g : E → V × V) (a : Fin 4 → V) (p : Pattern)
    (H : Fin 3 → E → ℕ) (R : E → ℕ) : Prop where
  simple : ∀ i e, H i e ≤ 1
  bound : ∀ e, R e ≤ 1
  loads : ∀ e, (∑ i, H i e) + R e = 2
  connected : ∀ i, Connected g (univ.filter fun e => 0 < H i e)
  repair : ∀ f : Fin 4 → Bool, (∑ j, bit (f j)) = 0 →
    ∃ (r : Fin 3 → Pattern) (J : Fin 3 → E → ℕ),
      (∀ i j, parity (r i) j = layout p f false i j) ∧
      J 0 = 0 ∧ (∀ e, (∑ i, J i e) = R e) ∧ ∀ i, Fills g a (r i) (H i + J i)

/-- Price only the reserve, before the request arrives. -/
def Ready (g : E → V × V) (a : Fin 4 → V) (p : Pattern) (M : E → ℕ) (w : E → ℝ) : Prop :=
  ∃ H R, Responds g a p H R ∧ H 0 = M ∧ 2 * price w R ≤ ∑ e, w e

/-- Start with the given boundary pattern. The internal rows may depend
on the second request. -/
def Starts (g : E → V × V) (a : Fin 4 → V) (p : Pattern) : Prop :=
  ∀ f : Fin 4 → Bool, (∑ j, bit (f j)) = 0 → FillsThree g a (layout p f false)

/-- The first internal row is fixed. The other rows can depend on the
request. This permits a fixed first walk with a repeated vertex. -/
def Prescribes (g : E → V × V) (a : Fin 4 → V) (p : Pattern) (M : E → ℕ) : Prop :=
  ∀ f : Fin 4 → Bool, (∑ j, bit (f j)) = 0 →
    ∃ (r : Fin 3 → Pattern) (W : Fin 3 → E → ℕ),
      (∀ i j, parity (r i) j = layout p f false i j) ∧ W 0 = M ∧
      (∀ e, (∑ i, W i e) = 2) ∧ ∀ i, Fills g a (r i) (W i)

theorem Ready.prescribes {M : E → ℕ} {w : E → ℝ} (h : Ready g a p M w) :
    Prescribes g a p M := by
  intro f hf
  obtain ⟨H,R,h,h₀,_⟩ := h
  obtain ⟨r,J,hr,hJ,hs,he⟩ := h.repair f hf
  exact ⟨r,fun i => H i + J i,hr,by simp only [hJ,add_zero,h₀],fun e => by
    simp only [Pi.add_apply,sum_add_distrib,hs,h.loads],he⟩

theorem Prescribes.starts {M : E → ℕ} (h : Prescribes g a p M) : Starts g a p := by
  intro f hf
  obtain ⟨r,W,hr,_,hs,he⟩ := h f hf
  exact ⟨r,W,hr,hs,he⟩

variable [DecidableEq E] {T L : Finset E}

private theorem cast_crossing (g : E → V × V) (T : Finset E) (z : V → Bool) :
    (crossing g (fun e => (decide (e ∈ T)).toNat) z : 𝔽) =
      ∑ e ∈ T, (bit (z (g e).1) + bit (z (g e).2)) := by
  have hsum (f : E → 𝔽) : (∑ e ∈ T, f e) = ∑ e, if e ∈ T then f e else 0 := by simp
  rw [crossing,Nat.cast_sum,hsum]
  apply sum_congr rfl
  intro e _
  by_cases h : e ∈ T <;> cases z (g e).1 <;> cases z (g e).2 <;>
    simp [bit,h,CharTwo.add_self_eq_zero]

theorem split_reserve [Fintype V] (ht : Connected g T) (A : Finset E)
    (a : Fin 4 → V) (q : Pattern) :
    ∃ D ⊆ T, ∀ z, Even (crossing g (fun e => (decide (e ∈ A)).toNat +
      (decide (e ∈ D)).toNat) z + pins q (z ∘ a)) := by
  let target (f : V → 𝔽) := (∑ e ∈ A, (f (g e).1 + f (g e).2)) +
    ∑ j, bit (parity q j) * f (a j)
  have hadd (x y) : target (x + y) = target x + target y := by
    simp only [target,Pi.add_apply,mul_add,sum_add_distrib]
    ring
  have hz : target (fun _ => 1) = 0 := by
    have h : ∀ q : Pattern, (∑ j, bit (parity q j)) = 0 := by
      simp only [Fin.sum_univ_four]
      decide
    simp [target,CharTwo.add_self_eq_zero,h]
  obtain ⟨D,hd⟩ := subset_parity_exists (fun e : T => g e.val)
    (fun f hf => ht f fun e he => hf ⟨e,he⟩) target hadd hz
  let D' : Finset E := D.map ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨D',fun e he => ?_,fun z => ?_⟩
  · obtain ⟨t,_,rfl⟩ := mem_map.mp he
    exact t.property
  have hc : crossing g (fun e => (decide (e ∈ A)).toNat + (decide (e ∈ D')).toNat) z =
      crossing g (fun e => (decide (e ∈ A)).toNat) z +
        crossing g (fun e => (decide (e ∈ D')).toNat) z := by
    simp only [crossing,ite_add_zero,sum_add_distrib]
  have hp : (pins q (z ∘ a) : 𝔽) = ∑ j, bit (parity q j) * bit (z (a j)) := by
    rw [pins,Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    simp only [Function.comp_apply]
    exact (show ∀ b c : Bool, ((if b then c.toNat else 0 : ℕ) : 𝔽) = bit c * bit b by
      decide) _ _
  rw [← ZMod.eq_zero_iff_even,hc,Nat.cast_add,Nat.cast_add,cast_crossing,cast_crossing,hp]
  have he : (∑ e ∈ D', (bit (z (g e).1) + bit (z (g e).2))) = target (bit ∘ z) := by
    unfold D'
    rw [sum_map]
    exact hd (bit ∘ z)
  rw [he,add_right_comm]
  exact CharTwo.add_self_eq_zero (target (bit ∘ z))

omit [DecidableEq E] in
theorem third_parity {r : Fin 3 → Pattern} {f : Fin 4 → Bool}
    (hr : ∀ i j, parity (r i) j = layout p f false i j)
    (W : Fin 3 → E → ℕ) (hW : ∀ e, (∑ i, W i e) = 2) (z : V → Bool)
    (h₀ : Even (crossing g (W 0) z + pins (r 0) (z ∘ a)))
    (h₁ : Even (crossing g (W 1) z + pins (r 1) (z ∘ a))) :
    Even (crossing g (W 2) z + pins (r 2) (z ∘ a)) := by
  have he : Even (∑ i, (crossing g (W i) z + pins (r i) (z ∘ a))) := by
    rw [sum_add_distrib]
    apply Even.add
    · unfold crossing
      rw [sum_comm]
      exact Finset.even_sum _ (fun e _ => by rw [← ite_sum_zero,hW]; split <;> decide)
    unfold pins
    rw [sum_comm]
    apply Finset.even_sum
    intro j _
    rw [← ite_sum_zero]
    split
    · simp only [hr,layout]
      exact (show ∀ u v : Bool, Even (∑ i, (mask u v (triple false i)).toNat) by
        simp only [Fin.sum_univ_three,Nat.even_iff]; decide) _ _
    decide
  rw [Fin.sum_univ_three] at he
  exact (Nat.even_add.mp he).mp (h₀.add h₁)

/-- The first row is fixed. Each request divides the same reserve into two joins. -/
theorem Reserve.first_row [Fintype V] {w : E → ℝ} (h : Reserve g L w)
    (hL : Fills g a p (fun e => (decide (e ∈ L)).toNat)) :
    Ready g a p (fun e => (decide (e ∈ L)).toNat) w := by
  obtain ⟨F,hF,hs,hw⟩ := h
  let H (i : Fin 3) (e : E) := (decide (e ∈ if i = 0 then L else F i)).toNat
  let R (e : E) := (decide (e ∈ F 0)).toNat
  have hsum (e) : (∑ i, H i e) + R e = 2 := by
    have h := hs e
    have he (T : Finset E) : (if e ∈ T then 1 else 0 : ℕ) = (decide (e ∈ T)).toNat := by
      by_cases h : e ∈ T <;> simp [h]
    simp only [RailBridge.copies,Fin.sum_univ_three,he] at h
    simp only [Fin.sum_univ_three,H,R,if_true,if_false,show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide]
    omega
  have hc (i) : Connected g (univ.filter fun e => 0 < H i e) := by
    by_cases hi : i = 0
    · simpa only [H,hi,if_true] using hL.connected
    have he : (univ.filter fun e => 0 < H i e) = F i := by
      ext e
      by_cases h : e ∈ F i <;> simp [H,hi,h]
    rw [he]
    exact hF i
  have ht : ∀ b : Bool, b.toNat ≤ 1 := by decide
  refine ⟨H,R,⟨fun i e => ht _,fun e => ht _,hsum,hc,?_⟩,rfl,?_⟩
  · intro f hf
    obtain ⟨t,ht⟩ := patterns p f hf
    let r := t ∘ triple false
    have hr (i j) : parity (r i) j = layout p f false i j := ht _ _
    obtain ⟨D,hd,he⟩ := split_reserve (hF 0) (F 1) a (r 1)
    let J : Fin 3 → E → ℕ := ![0, fun e => (decide (e ∈ D)).toNat,
      fun e => (decide (e ∈ F 0 \ D)).toNat]
    have hJ (e) : (∑ i, J i e) = R e := by
      by_cases h : e ∈ D
      · simp [Fin.sum_univ_three,J,R,h,hd h]
      by_cases h' : e ∈ F 0 <;> simp [Fin.sum_univ_three,J,R,h,h']
    refine ⟨r,J,hr,rfl,hJ,fun i => ⟨connected_mono (hc i) ?_,fun z => ?_⟩⟩
    · exact fun e h => mem_filter.mpr ⟨mem_univ _,Nat.add_pos_left (mem_filter.mp h).2 _⟩
    have hp : pins (r 0) (z ∘ a) = pins p (z ∘ a) := by
      simp [pins,hr,layout,mask,triple]
    have h₀ : Even (crossing g (H 0 + J 0) z + pins (r 0) (z ∘ a)) := by
      rw [hp,show J 0 = 0 from rfl,add_zero]
      exact hL.even z
    have h₁ : Even (crossing g (H 1 + J 1) z + pins (r 1) (z ∘ a)) := he z
    have hw' (e) : (∑ i, (H i + J i) e) = 2 := by
      simp only [Pi.add_apply,sum_add_distrib,hJ,hsum]
    fin_cases i
    · exact h₀
    · exact h₁
    exact third_parity hr (fun i => H i + J i) hw' z h₀ h₁
  have hp : price w R = ∑ e ∈ F 0, w e := by
    have he (e) : w e * R e = if e ∈ F 0 then w e else 0 := by
      by_cases h : e ∈ F 0 <;> simp [R,h]
    simp [price,he]
  rwa [hp]

#print axioms Reserve.first_row
#print axioms Ready.prescribes

end
end CutParityLaw.Six
