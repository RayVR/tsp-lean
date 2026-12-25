import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A parity test for a binary bilinear map

The test permits an arbitrary linear change of the map in its second argument.
It gives a preimage modulo a specified vector, with one bit fixed.
-/

namespace RailBridge.Binary
open Finset
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

private theorem double_bit (x : 𝔽) : x + x = 0 := by revert x; decide

private theorem pair_sum (f : 𝔽 → 𝔽) : ∑ i, f i = f 0 + f 1 := by
  rw [show (univ : Finset 𝔽) = {0,1} by decide,sum_insert (by decide),sum_singleton]

variable {V W : Type} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  [AddCommGroup W] [Module 𝔽 W] [Fintype W]

omit [Module 𝔽 W] [Fintype W] in
/-- Each fiber has even size. Thus a binary sum that is constant on each fiber is zero. -/
theorem cancel_sum (f : V → W) (ha : ∀ x y, f (x+y) = f x + f y)
    (hn : ¬Function.Injective f) (g : V → 𝔽) (hg : ∀ x y, f x = f y → g x = g y) :
    ∑ z, g z = 0 := by
  obtain ⟨x,y,hf,hxy⟩ : ∃ x y, f x = f y ∧ x ≠ y := by
    by_contra h'
    exact hn fun x y hxy => Classical.byContradiction fun he => h' ⟨x,y,hxy,he⟩
  have hc : f (x-y) = 0 := by
    apply add_right_cancel (b := f y)
    rw [← ha,sub_add_cancel,zero_add,hf]
  refine sum_involution (fun z _ => z + (x-y)) ?_ ?_ ?_ ?_
  · intro z _
    have he : f (z + (x-y)) = f z := by rw [ha,hc,add_zero]
    rw [hg _ _ he,double_bit]
  · intro z _ _ he
    exact hxy (sub_eq_zero.mp (add_eq_left.mp he))
  · exact fun _ _ => mem_univ _
  · intro z _
    have hs : (x-y)+(x-y) = 0 := by
      simpa only [add_smul,one_smul,zero_smul] using congrArg (fun t : 𝔽 => t • (x-y)) (double_bit 1)
    exact (add_assoc z (x-y) (x-y)).trans (by rw [hs,add_zero])

variable [DecidableEq W]

/-- Sum the binary weights of one fiber. -/
def paritySum (f : V → W) (a : V → 𝔽) (u : W) : 𝔽 :=
  ∑ x, if f x = u then a x else 0

/-- In equal dimensions the difference of two fiber sums is invariant
under translation of the two targets and of the weights. -/
theorem translate_sum (h : Fintype.card V = Fintype.card W)
    (f : V → W) (ha : ∀ x y, f (x+y) = f x + f y)
    (a : V → 𝔽) (hb : ∀ x y, a (x+y) = a x + a y) (u p : W) (d : 𝔽) :
    paritySum f a 0 + paritySum f a u =
      paritySum f (fun x => a x + d) p + paritySum f (fun x => a x + d) (p+u) := by
  let l (t : 𝔽 × 𝔽 × V) := (f t.2.2 - (t.1 • p + t.2.1 • u), a t.2.2 + t.1 * d)
  have hl (t r) : l (t+r) = l t + l r := by
    simp only [l,Prod.fst_add,Prod.snd_add,ha,hb,add_smul,add_mul,Prod.mk_add_mk]
    congr 1 <;> abel
  have hn : ¬Function.Injective l := by
    intro he
    have hi := Fintype.card_le_of_injective l he
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,ZMod.card,← h] at hi
    have := Fintype.card_pos (α := V)
    omega
  have hs := cancel_sum l hl hn (fun t => if (l t).1 = 0 then (l t).2 else 0)
    (by intro x y he; exact congrArg (fun p : W × 𝔽 => if p.1 = 0 then p.2 else 0) he)
  simp only [Fintype.sum_prod_type,pair_sum,l,sub_eq_zero,zero_smul,one_smul,zero_mul,one_mul,
    add_zero,zero_add] at hs
  have he : ∀ i j : 𝔽, i+j = 0 → i = j := by decide
  exact he _ _ hs

private theorem onto_of_odd (h : Fintype.card V = Fintype.card W)
    (f : V → W) (ha : ∀ x y, f (x+y) = f x + f y)
    (a : V → 𝔽) (hb : ∀ x y, a (x+y) = a x + a y) (u : W)
    (hne : paritySum f a 0 + paritySum f a u ≠ 0) :
    ∀ w, ∃ y, ∃ t : 𝔽, f y + t • u = w := by
  let l (p : 𝔽 × V) := (f p.2 - p.1 • u, a p.2)
  have hl (t r) : l (t+r) = l t + l r := by
    simp only [l,Prod.fst_add,Prod.snd_add,ha,hb,add_smul,Prod.mk_add_mk]
    congr 1
    abel
  have hi : Function.Injective l := by
    intro x y he
    by_contra hxy
    have hs := cancel_sum l hl (fun hi => hxy (hi he)) (fun t => if (l t).1 = 0 then (l t).2 else 0)
      (by intro x y he; exact congrArg (fun p : W × 𝔽 => if p.1 = 0 then p.2 else 0) he)
    apply hne
    simpa only [Fintype.sum_prod_type,pair_sum,l,sub_eq_zero,zero_smul,one_smul,paritySum] using hs
  have hs := ((Fintype.bijective_iff_injective_and_card l).mpr
    ⟨hi,by rw [Fintype.card_prod,Fintype.card_prod,h,mul_comm]⟩).2
  intro w
  obtain ⟨⟨t,y⟩,hw⟩ := hs (w,0)
  exact ⟨y,-t,by rw [neg_smul,← sub_eq_add_neg]; exact congrArg Prod.fst hw⟩

variable (B : V → V → W) (a b : V → 𝔽)
    (hcard : Fintype.card V = Fintype.card W)
    (hadd : ∀ x y z, B (x+y) z = B x z + B y z)
    (hsym : ∀ x y, B x y = B y x)
    (ha : ∀ x y, a (x+y) = a x + a y) (hb : ∀ x y, b (x+y) = b x + b y)

private def markSum (u : W) : 𝔽 :=
  ∑ y, paritySum (fun x => B x y) a u * b y

include hcard hadd ha in
private theorem markSum_change (u p : W) :
    markSum B a b 0 + markSum B a b u = markSum B a b p + markSum B a b (p+u) := by
  unfold markSum
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [← add_mul,← add_mul]
  have ht := translate_sum hcard (fun x => B x y) (fun x z => hadd x z y) a ha u p 0
  simpa only [add_zero] using congrArg (· * b y) ht

include hcard hadd ha in
private theorem markSum_swap (u : W) (D : V → W) (d : 𝔽) :
    markSum B a b 0 + markSum B a b u =
      ∑ x, (a x + d) * (paritySum (fun y => B x y - D y) b 0 +
        paritySum (fun y => B x y - D y) b u) := by
  unfold markSum
  rw [← sum_add_distrib]
  simp_rw [← add_mul]
  have ht (y) := translate_sum hcard (fun x => B x y) (fun x z => hadd x z y) a ha u (D y) d
  simp_rw [ht]
  unfold paritySum
  simp only [← sum_add_distrib,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [sub_eq_zero,sub_eq_iff_eq_add,add_comm u (D y),add_mul,mul_add,ite_mul,
    mul_ite,zero_mul,mul_zero,zero_add]

include hcard hadd hsym ha hb in
private theorem markSum_onto (u : W) (hne : markSum B a b 0 + markSum B a b u ≠ 0)
    (D : V → W) (hD : ∀ x y, D (x+y) = D x + D y) (v : 𝔽) :
    ∃ x, a x = v ∧ ∀ w, ∃ y, ∃ t : 𝔽, B x y - D y + t • u = w := by
  rw [markSum_swap B a b hcard hadd ha u D (v+1)] at hne
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hx' := left_ne_zero_of_mul hx
  have he : a x = v := (by decide : ∀ p q : 𝔽, p + (q + 1) ≠ 0 → p = q) _ _ hx'
  refine ⟨x,he,onto_of_odd hcard (fun y => B x y - D y) ?_ b hb u (right_ne_zero_of_mul hx)⟩
  intro y z
  dsimp only
  rw [hsym x (y+z),hadd,hsym y x,hsym z x,hD]
  abel

variable (halt : ∀ x, B x x = 0) (hwide : 4 < Fintype.card V)

omit [Module 𝔽 V] [Module 𝔽 W] [Fintype W] [AddCommGroup V] [AddCommGroup W] in
private theorem markSum_eq (u : W) :
    markSum B a b u = ∑ x, ∑ y, if B x y = u then a x * b y else 0 := by
  simp only [markSum,paritySum,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]

include hsym halt ha hb hwide in
omit [Module 𝔽 W] [Fintype W] in
private theorem markSum_zero (u : W)
    (h : ∀ x y, B x y = u → a x * b y + a y * b x = 0) :
    markSum B a b u = 0 := by
  classical
  let f (p : V × V) := if B p.1 p.2 = u then a p.1 * b p.2 else 0
  let S : Finset (V × V) := univ.filter fun p => p.1 ≠ p.2
  have hs : ∑ p ∈ S, f p = 0 := by
    refine sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ _
      by_cases he : B x y = u
      · simpa only [f,Prod.swap,hsym y x,he,if_true] using h x y he
      simp [f,hsym y x,he]
    · rintro ⟨x,y⟩ hx _ he
      exact (mem_filter.mp hx).2 (congrArg Prod.snd he)
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _,Ne.symm (mem_filter.mp hp).2⟩
    · exact fun _ _ => rfl
  have hd : ∑ x, a x * b x = 0 := by
    refine cancel_sum (fun x => (a x,b x)) ?_ ?_ _ ?_
    · intro x y
      simp [ha,hb]
    · exact fun hi => (not_le.mpr hwide) (by simpa using Fintype.card_le_of_injective _ hi)
    · intro x y e
      exact congrArg (fun p : 𝔽 × 𝔽 => p.1 * p.2) e
  rw [markSum_eq,← Fintype.sum_prod_type' (f := fun x y => f (x,y))]
  have hr := sum_filter_add_sum_filter_not (s := univ) (fun p : V × V => p.1 ≠ p.2) f
  rw [← hr,hs,zero_add,sum_filter,Fintype.sum_prod_type]
  simp only [not_ne_iff]
  simp_rw [Fintype.sum_ite_eq]
  by_cases hu : u = 0
  · simpa [f,halt,hu] using hd
  simp [f,halt,Ne.symm hu]

/-- The number of ordered pairs that give the value u. -/
def pairCount (u : W) : ℕ :=
  ∑ x, ∑ y, if B x y = u then 1 else 0

include hsym in
omit [Module 𝔽 V] [Module 𝔽 W] [Fintype W] [AddCommGroup V] [AddCommGroup W] in
private theorem markSum_count (u : W)
    (h : ∀ x y, B x y = u → a x * b y + a y * b x = 1) :
    pairCount B u % 4 = 2 * (markSum B a b u).val := by
  let f (x y : V) : ℕ := if B x y = u then (a x * b y).val else 0
  have hc : pairCount B u = (∑ x, ∑ y, f x y) + ∑ y, ∑ x, f x y := by
    -- Count the two orders at once.
    unfold pairCount
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    unfold f
    rw [hsym y x]
    split
    · rename_i he
      have h1 : ∀ p q : 𝔽, p + q = 1 → 1 = p.val + q.val := by decide
      exact h1 _ _ (h x y he)
    simp
  have he : markSum B a b u = ((∑ x, ∑ y, f x y : ℕ) : 𝔽) := by
    rw [markSum_eq]
    simp [f,Nat.cast_ite]
  have hg : (∑ y, ∑ x, f x y) = (∑ x, ∑ y, f x y) := sum_comm
  rw [hc,hg,he,ZMod.val_natCast]
  omega

include hsym halt ha hb hadd hcard hwide in
private theorem same_coordinate (p : W → 𝔽)
    (hp : ∀ u v, p (u+v) = p u + p v)
    (hd : ∀ x y, a x * b y + a y * b x = p (B x y))
    {u v : W} (hu : p u = 1) (hv : p v = 1) :
    pairCount B u % 4 = pairCount B v % 4 := by
  have hp0 : p 0 = 0 := by
    have h := hp 0 0
    rwa [zero_add,double_bit] at h
  have hz (w : W) (hw : p w = 0) : markSum B a b w = 0 :=
    markSum_zero B a b hsym ha hb halt hwide w fun x y e => by rw [hd,e,hw]
  have he := markSum_change B a b hcard hadd ha u v
  rw [hz 0 hp0,hz (v+u) (by rw [hp,hv,hu,double_bit]),zero_add,add_zero] at he
  rw [markSum_count B a b hsym u (fun x y e => by rw [hd,e,hu]),
    markSum_count B a b hsym v (fun x y e => by rw [hd,e,hv]),he]

include hsym halt hadd hcard hwide in
/-- All nonzero fibers have the same count modulo four.
Each nonzero value must have a coordinate that comes from two local bits. -/
theorem common_residue (hc : ∀ u : W, u ≠ 0 →
    ∃ a b : V → 𝔽, ∃ p : W → 𝔽, (∀ x y, a (x+y) = a x + a y) ∧
      (∀ x y, b (x+y) = b x + b y) ∧ (∀ x y, p (x+y) = p x + p y) ∧
      (∀ x y, a x * b y + a y * b x = p (B x y)) ∧ p u = 1)
    (u v : W) (hu : u ≠ 0) (hv : v ≠ 0) :
    pairCount B u % 4 = pairCount B v % 4 := by
  obtain ⟨a₁,b₁,p,ha₁,hb₁,hp,hd₁,h₁⟩ := hc u hu
  obtain ⟨a₂,b₂,q,ha₂,hb₂,hq,hd₂,h₂⟩ := hc v hv
  obtain ⟨w,hp',hq'⟩ : ∃ w, p w = 1 ∧ q w = 1 := by
    by_cases h : p v = 1
    · exact ⟨v,h,h₂⟩
    by_cases h' : q u = 1
    · exact ⟨u,h₁,h'⟩
    have h0 : ∀ a : 𝔽, a ≠ 1 → a = 0 := by decide
    exact ⟨u+v,by rw [hp,h₁,h0 _ h,add_zero],by rw [hq,h₂,h0 _ h',zero_add]⟩
  exact (same_coordinate B a₁ b₁ hcard hadd hsym ha₁ hb₁ halt hwide p hp hd₁ h₁ hp').trans
    (same_coordinate B a₂ b₂ hcard hadd hsym ha₂ hb₂ halt hwide q hq hd₂ hq' h₂)

include hwide in
omit [Module 𝔽 W] [AddCommGroup W] in
private theorem total_count : 4 ∣ ∑ u, pairCount B u := by
  have he : 2 ∣ Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := 𝔽), ZMod.card] at hwide ⊢
    apply dvd_pow_self
    intro h
    simp [h] at hwide
  unfold pairCount
  rw [sum_comm]
  have hh (x : V) : (∑ u, ∑ y, if B x y = u then 1 else 0) = Fintype.card V := by
    rw [sum_comm]
    simp
  simp_rw [hh]
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_dvd_mul he he

include hsym halt hadd ha hb hcard hwide in
/-- A residue of two permits each value of the specified bit.
The image of the new map and the vector u together span the target. -/
theorem prescribed_bit (hc : ∀ u : W, u ≠ 0 →
    ∃ a b : V → 𝔽, ∃ p : W → 𝔽, (∀ x y, a (x+y) = a x + a y) ∧
      (∀ x y, b (x+y) = b x + b y) ∧ (∀ x y, p (x+y) = p x + p y) ∧
      (∀ x y, a x * b y + a y * b x = p (B x y)) ∧ p u = 1)
    (hr : pairCount B 0 % 4 = 2) (u : W) (hu : u ≠ 0)
    (hd : ∀ x y, B x y = u → a x * b y + a y * b x = 1)
    (hz : ∀ x y, B x y = 0 → a x * b y + a y * b x = 0)
    (D : V → W) (hD : ∀ x y, D (x+y) = D x + D y) (v : 𝔽) :
    ∃ x, a x = v ∧ ∀ w, ∃ y, ∃ t : 𝔽, B x y - D y + t • u = w := by
  refine markSum_onto B a b hcard hadd hsym ha hb u ?_ D hD v
  rw [markSum_zero B a b hsym ha hb halt hwide _ hz,zero_add]
  intro he
  have hh := markSum_count B a b hsym _ hd
  rw [he,ZMod.val_zero,mul_zero] at hh
  have hq : 4 ∣ ∑ w ∈ univ.erase (0 : W), pairCount B w := by
    apply dvd_sum
    intro w hw
    exact Nat.dvd_of_mod_eq_zero
      ((common_residue B hcard hadd hsym halt hwide hc w u (mem_erase.mp hw).1 hu).trans hh)
  have ht := total_count B hwide
  rw [← add_sum_erase _ _ (mem_univ (0 : W))] at ht
  omega

#print axioms prescribed_bit

end
end RailBridge.Binary
