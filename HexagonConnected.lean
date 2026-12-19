import HexagonPattern
import HexagonParity
import PathSubtour

/-!
# Connectivity across the doubled bridges

Let the endpoints of each edge of positive multiplicity have the same color.
Restrict one color to a side of a doubled bridge.
The cut contains at most two light edges and no other edges.
Parity forces equality of their endpoint colors.
This restores the equalities on the heavy edges before the toggles.
-/

namespace Hexagon

open Finset CutParityLaw

variable {V E : Type} [Fintype V] [Fintype E] {w : Wiring V E}
    {m : E → ℕ} (hm : Walk w m) (q : V → Option Slot) (r : E → Bool)

include hm

theorem Walk.cut_even (g : City V → Bool) :
    Even (crossing w.link (w.count m q r) g) := by
  let f (p : City V) := (if g p then 1 else 0 : ZMod 2)
  have hp := expanded_parity w m q r (fun v =>
    base_even (m ∘ w.edge v) (fun _ => hm.bound _) (hm.even v) (q v) (w.view v r)) f
  rw [← ZMod.eq_zero_iff_even, crossing, Nat.cast_sum, ← hp]
  apply sum_congr rfl
  intro a _
  simp only [f]
  cases g (w.link a).1 <;> cases g (w.link a).2 <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

variable {g : City V → Bool}
    (hg : ∀ a, 0 < w.count m q r a → g (w.link a).1 = g (w.link a).2)

include hg

private theorem bridge_tips (e : E) (he : m e = 2) (s : Bool) :
    g (w.tip e s false) = g (w.tip e s true) := by
  classical
  obtain ⟨t,ht,hrest⟩ := hm.bridge e he
  let z (x : City V) := g x && t x.1
  let h (a : Label V E) := if z (w.link a).1 ≠ z (w.link a).2 then w.count m q r a else 0
  have h0 (a) (ht' : 0 < w.count m q r a →
      t (w.link a).1.1 = t (w.link a).2.1) : h a = 0 := by
    by_cases hpos : 0 < w.count m q r a
    · simp [h,z,hg _ hpos,ht' hpos]
    simp [h,Nat.eq_zero_of_not_pos hpos]
  have hu : (∑ a, h (.inl a)) = 0 :=
    sum_eq_zero fun _ _ => h0 _ fun _ => rfl
  have hh : (∑ a, h (.inr (.inl a))) = 0 :=
    sum_eq_zero fun _ _ => h0 _ fun _ => rfl
  have heq (b : Bool) : g (w.tip e false b) = g (w.tip e true b) :=
    hg (.inr (.inr (e,b))) (by simp [Wiring.count,lightCount,he])
  have hs (b : Bool) : h (.inr (.inr (e,b))) = (g (w.tip e false b)).toNat := by
    have hne : t (w.tip e false b).1 ≠ t (w.tip e true b).1 := ht
    simp only [h,Wiring.link,z,← heq,Wiring.count,lightCount,he,↓reduceIte]
    cases g (w.tip e false b) <;> simp [hne]
  have ho (e' : E) (hne : e' ≠ e) :
      (∑ b, h (.inr (.inr (e',b)))) = 0 := by
    apply sum_eq_zero
    intro b _
    apply h0
    intro hpos
    apply hrest e' hne
    by_contra hnone
    simp [Wiring.count,lightCount,Nat.eq_zero_of_not_pos hnone] at hpos
  have hc : Even (∑ a, h a) := hm.cut_even q r z
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hu, hh, zero_add, zero_add,
    Fintype.sum_prod_type, sum_eq_single_of_mem e (mem_univ _) (fun d _ => ho d),
    Fintype.sum_bool, hs, hs, Nat.even_iff] at hc
  have heq' : g (w.tip e false false) = g (w.tip e false true) := by
    revert hc
    cases g (w.tip e false false) <;> cases g (w.tip e false true) <;> decide
  cases s
  · exact heq'
  rw [← heq, ← heq, heq']

private theorem original_slot (v : V) (i : Slot)
    (hp : 0 < baseCount (pair (m ∘ w.edge v)) (q v) (w.view v r) i) :
    g (v,i,false) = g (v,i,true) := by
  by_cases hd : m (w.edge v i) = 2
  · obtain ⟨e,s,h⟩ : ∃ e s, w.port (e,s) = (v,i) := by
      obtain ⟨⟨e,s⟩,h⟩ := w.port.surjective (v,i)
      exact ⟨e,s,h⟩
    have hi : w.edge v i = e := by simp [Wiring.edge,← h]
    rw [hi] at hd
    have he := bridge_tips hm q r hg e hd s
    simp only [Wiring.tip,h] at he
    cases hf : w.flip (v,i) <;> rw [hf] at he
    · exact he
    exact he.symm
  apply hg (.inr (.inl (v,i)))
  simpa only [Wiring.count,heavyCount,Function.comp_apply,hd,↓reduceIte] using hp

theorem Walk.constant : ∀ x y, g x = g y := by
  have hf (v : V) : ∀ a b : Corner, g (v,a) = g (v,b) :=
    base_connected (pair (m ∘ w.edge v)) (q v) (w.view v r) (fun a => g (v,a))
      (fun i => hg (.inl (v,i))) (original_slot hm q r hg v)
  let z (v : V) := g (v,0,false)
  have he (x : City V) : g x = z x.1 := hf x.1 x.2 (0,false)
  have hc : ∀ v u, z v = z u := by
    apply hm.connected z
    intro e hpos
    have hp : 0 < w.count m q r (.inr (.inr (e,r e))) := by
      have := hm.bound e
      simp only [Wiring.count,lightCount]
      split_ifs <;> simp_all only [and_true,not_true_eq_false] <;> omega
    exact (he (w.tip e false (r e))).symm.trans ((hg _ hp).trans (he (w.tip e true (r e))))
  exact fun x y => (he x).trans ((hc _ _).trans (he y).symm)

omit hg in
theorem Walk.cut (g : City V → Bool) (h : PathSubtour.Nonconstant g) :
    2 ≤ crossing w.link (w.count m q r) g ∧ Even (crossing w.link (w.count m q r) g) := by
  have he := hm.cut_even q r g
  refine ⟨?_, he⟩
  suffices hp : 0 < crossing w.link (w.count m q r) g by
    obtain ⟨n,hn⟩ := he
    omega
  by_contra! hz
  obtain ⟨x,y,hxy⟩ := h
  apply hxy
  apply hm.constant q r _ x y
  intro a hpos
  by_contra hne
  have hh := single_le_sum (s := univ)
    (f := fun b => if g (w.link b).1 ≠ g (w.link b).2 then w.count m q r b else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ a)
  change g (w.link a).1 ≠ g (w.link a).2 at hne
  simp only [if_pos hne] at hh
  exact (not_le_of_gt hpos) (hh.trans hz)

#print axioms Walk.cut

end Hexagon
