import JoinMass
import BridgeExchange
import ParityTour

/-!
# A cut with two or four contacts

Count each occurrence of a cut edge as a different contact.
The endpoints need not be distinct. Each internal component must meet a contact.
-/

namespace RailBridge.Join

open Finset

noncomputable section

variable {V W E F : Type} [Fintype E] [Fintype F] {n : ℕ}

def Attached (e : E → V × V) (a : Fin n → V) : Prop :=
  (∀ f : V → ZMod 2, (∑ x, (f (e x).1 + f (e x).2)) + (∑ k, f (a k)) = 0) ∧
  ∀ f : V → ZMod 2, (∀ x, f (e x).1 = f (e x).2) → (∀ k, f (a k) = 0) → ∀ v, f v = 0

def Obstructs (e : E → V × V) (a : Fin n → V) (s : Fin n → ZMod 2) : Prop :=
  (∀ k : Fin n, k.val = 0 → s k = 0) ∧ s ≠ 0 ∧
    ∃ f : V → ZMod 2, (∀ x, f (e x).1 = f (e x).2) ∧ ∀ k, f (a k) = s k

def edges (e : E → V × V) (a : Fin n → V) (d : F → W × W) (b : Fin n → W) :
    E ⊕ F ⊕ Fin n → (V ⊕ W) × (V ⊕ W)
  | .inl x => (.inl (e x).1, .inl (e x).2)
  | .inr (.inl y) => (.inr (d y).1, .inr (d y).2)
  | .inr (.inr k) => (.inl (a k), .inr (b k))

private theorem connected_zmod {X Y : Type} [Fintype X] (g : X → Y × Y) :
    Connected g univ ↔
    ∀ f : Y → ZMod 2, (∀ x, f (g x).1 = f (g x).2) → ∀ u v, f u = f v := by
  let φ : ZMod 2 ≃ Bool := finTwoEquiv
  constructor
  · intro h f hf u v
    exact φ.injective (h (φ ∘ f) (fun x _ => congrArg φ (hf x)) u v)
  intro h f hf u v
  exact φ.symm.injective (h (φ.symm ∘ f) (fun x => congrArg φ.symm (hf x (mem_univ _))) u v)

variable {e : E → V × V} {a : Fin n → V} {d : F → W × W} {b : Fin n → W}

private theorem twice (x : ZMod 2) : x + x = 0 := by revert x; decide

private theorem zeros (hl : Attached e a)
    (f : V → ZMod 2) (hf : ∀ x, f (e x).1 = f (e x).2) :
    ∑ k, f (a k) = 0 := by
  simpa only [hf, twice, sum_const_zero, zero_add] using hl.1 f

theorem connected_no_obstruction (he : Connected e univ) (s : Fin n → ZMod 2) :
    ¬ Obstructs e a s := by
  rintro ⟨hs, hn, f, hf, ha⟩
  apply hn
  funext k
  let k₀ : Fin n := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  have h := (connected_zmod e).mp he f hf (a k) (a k₀)
  exact (ha k).symm.trans (h.trans ((ha k₀).trans (hs k₀ rfl)))

theorem two_no_obstruction {b : Fin 2 → V} (hl : Attached e b) (s : Fin 2 → ZMod 2) :
    ¬ Obstructs e b s := by
  rintro ⟨hs, hn, f, hf, ha⟩
  have he := zeros hl f hf
  simp [Fin.sum_univ_succ, ha, hs 0 rfl] at he
  apply hn
  funext k
  fin_cases k <;> simp [hs 0 rfl, he]

theorem four_obstruction {b : Fin 4 → V} (hl : Attached e b)
    {s : Fin 4 → ZMod 2} (hs : Obstructs e b s) :
    (s 1, s 2, s 3) = (0, 1, 1) ∨ (s 1, s 2, s 3) = (1, 0, 1) ∨
    (s 1, s 2, s 3) = (1, 1, 0) := by
  obtain ⟨h₀, hn, f, hf, ha⟩ := hs
  have he := zeros hl f hf
  simp [Fin.sum_univ_succ, ha, h₀ 0 rfl] at he
  have hc : ∀ x y z : ZMod 2, x + (y + z) = 0 →
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x,y,z) = (0,1,1) ∨ (x,y,z) = (1,0,1) ∨
      (x,y,z) = (1,1,0) := by decide
  refine (hc (s 1) (s 2) (s 3) he).resolve_left ?_
  rintro ⟨h₁, h₂, h₃⟩
  apply hn
  funext k
  fin_cases k <;> simp [h₀ 0 rfl, h₁, h₂, h₃]

private theorem three_bits :
    ∀ x y z u v w : ZMod 2, (¬ (x = 0 ∧ y = 0 ∧ z = 0)) ∧ (¬ (u = 0 ∧ v = 0 ∧ w = 0)) ∧
      x + (y + z) = 0 ∧ u + (v + w) = 0 ∧ x * u + (y * v + z * w) = 0 →
      x = u ∧ y = v ∧ z = w := by decide

theorem unique_obstruction (hn : n = 2 ∨ n = 4) (hl : Attached e a)
    (s t : Fin n → ZMod 2) (hs : Obstructs e a s) (ht : Obstructs e a t) : s = t := by
  rcases hn with rfl | rfl
  · exact (two_no_obstruction hl s hs).elim
  obtain ⟨hs0, hs, f, hf, ha⟩ := hs
  obtain ⟨ht0, ht, g, hg, hb⟩ := ht
  have hx : ∑ k, s k = 0 := by simp only [← ha]; exact zeros hl f hf
  have hy : ∑ k, t k = 0 := by simp only [← hb]; exact zeros hl g hg
  have hz : ∑ k, s k * t k = 0 := by
    simp only [← ha, ← hb]
    exact zeros hl (fun v => f v * g v) (fun x => by simp only [hf x, hg x])
  have hne (u : Fin 4 → ZMod 2) (h₀ : u 0 = 0) (h : u ≠ 0) :
      ¬ (u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0) := by
    intro hc
    apply h
    funext k
    fin_cases k <;> simp [h₀, hc.1, hc.2.1, hc.2.2]
  simp [Fin.sum_univ_succ, hs0 0 rfl, ht0 0 rfl] at hx hy hz
  obtain ⟨h₁, h₂, h₃⟩ := three_bits (s 1) (s 2) (s 3) (t 1) (t 2) (t 3)
    ⟨hne _ (hs0 0 rfl) hs, hne _ (ht0 0 rfl) ht, hx, hy, hz⟩
  funext k
  fin_cases k <;> simp [hs0 0 rfl, ht0 0 rfl, h₁, h₂, h₃]

theorem connected_iff (hn : 0 < n) (hl : Attached e a) (hr : Attached d b) :
    Connected (edges e a d b) univ ↔ ∀ s, Obstructs e a s → ¬ Obstructs d b s := by
  rw [connected_zmod]
  constructor
  · rintro hc s ⟨hs0, hs, f, hf, ha⟩ ⟨_, _, g, hg, hb⟩
    have hh : ∀ x, Sum.elim f g (edges e a d b x).1 = Sum.elim f g (edges e a d b x).2 := by
      rintro (x | y | k)
      · exact hf x
      · exact hg y
      · exact (ha k).trans (hb k).symm
    apply hs
    funext k
    let k₀ : Fin n := ⟨0, hn⟩
    exact (ha k).symm.trans ((hc _ hh (.inl (a k)) (.inl (a k₀))).trans
      ((ha k₀).trans (hs0 k₀ rfl)))
  intro h f hf
  let k₀ : Fin n := ⟨0, hn⟩
  let t := f (.inl (a k₀))
  let l := fun x => f (.inl x) - t
  let r := fun y => f (.inr y) - t
  let s := fun k => l (a k)
  have hs (k : Fin n) (hk : k.val = 0) : s k = 0 := by
    rw [show k = k₀ from Fin.ext hk]
    exact sub_self t
  have hel (x) : l (e x).1 = l (e x).2 := congrArg (· - t) (hf (.inl x))
  have her (y) : r (d y).1 = r (d y).2 := congrArg (· - t) (hf (.inr (.inl y)))
  have heq (k) : r (b k) = s k := congrArg (· - t) (hf (.inr (.inr k))).symm
  have hz : s = 0 := by
    apply Classical.byContradiction
    intro hc
    exact h s ⟨hs, hc, l, hel, fun _ => rfl⟩ ⟨hs, hc, r, her, heq⟩
  have hconst (x) : f x = t := by
    apply sub_eq_zero.mp
    rcases x with u | v
    · exact hl.2 l hel (fun k => congrFun hz k) u
    · exact hr.2 r her (fun k => (heq k).trans (congrFun hz k)) v
  exact fun u v => (hconst u).trans (hconst v).symm

theorem join_even (hl : Attached e a) (hr : Attached d b) (f : V ⊕ W → ZMod 2) :
    ∑ x, (f (edges e a d b x).1 + f (edges e a d b x).2) = 0 := by
  simp only [Fintype.sum_sum_type, edges]
  rw [sum_add_distrib (s := (univ : Finset (Fin n))), ← add_assoc, add_add_add_comm]
  exact (congrArg₂ (· + ·) (hl.1 (fun v => f (.inl v))) (hr.1 (fun w => f (.inr w)))).trans
    (zero_add _)

#print axioms unique_obstruction
#print axioms connected_iff
#print axioms join_even

end
end RailBridge.Join
