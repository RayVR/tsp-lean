import CapColors
import SplitExpansion

/-!
# Two-bit flows on cycles of visits

An edge is a path. Its two ports belong to cycles of the permutation.
The sum of the edge values on any union of cycles is zero.
A path internal to this union contributes twice.
-/

namespace RailBridge.CapWord
open Finset Binary Subdivision.LineCore

variable {E : Type} [Fintype E] [DecidableEq E] {R : Equiv.Perm (E × Bool)}

/-- A nowhere-zero flow on the multigraph with one vertex per cycle of visits. -/
def KleinFlow (R : Equiv.Perm (E × Bool)) : Prop :=
  ∃ z : E → Tint, (∀ e, z e ≠ 0) ∧
    ∀ S : Finset (E × Bool), (∀ p, p ∈ S ↔ R p ∈ S) → ∑ p ∈ S, z p.1 = 0

namespace Klein

private theorem integrate_bit {I : Type} [Fintype I] [DecidableEq I] (P : Equiv.Perm I)
    (z : I → ZMod 2)
    (hz : ∀ S : Finset I, (∀ p, p ∈ S ↔ P p ∈ S) → ∑ p ∈ S, z p = 0) :
    ∃ c : I → ZMod 2, ∀ p, c p + c (P.symm p) = z p := by
  let g := fun p => (p,P p)
  have he (u : I → ZMod 2) (hu : ∀ p ∈ univ \ (∅ : Finset I), diff g u p = 0) :
      ∑ p, z p * u p = 0 := by
    have h (p) : u p = u (P p) := sub_eq_zero.mp (hu p (by simp))
    let S := univ.filter fun p => u p = 1
    have hs : ∀ p, p ∈ S ↔ P p ∈ S := by
      intro p
      simp only [S,mem_filter,mem_univ,true_and,h p]
    rw [← hz S hs,sum_filter]
    refine sum_congr rfl ?_
    intro p _
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (u p) with hp | hp <;> simp [hp]
  obtain ⟨c,_,hc⟩ := Uniform.marked_boundary (g := g) ∅ z he
  refine ⟨c,?_⟩
  intro p
  have h := hc (fun a => if a = p then 1 else 0)
  have hh (a b : ZMod 2) : a - b = a + b := by
    exact (show ∀ a b : ZMod 2, a - b = a + b by decide) a b
  simpa [diff,g,hh,mul_add,mul_ite,sum_add_distrib,Equiv.apply_eq_iff_eq_symm_apply] using h

omit [Fintype E] [DecidableEq E] in
/-- A side potential gives conservation for each union of cycles. -/
theorem conserved {z : E → Tint} {c : E × Bool → Tint}
    (hc : ∀ p, c p + c (R.symm p) = z p.1) :
    ∀ S : Finset (E × Bool), (∀ p, p ∈ S ↔ R p ∈ S) → ∑ p ∈ S, z p.1 = 0 := by
  intro S hs
  have he : (∑ p ∈ S, c (R.symm p)) = ∑ p ∈ S, c p := by
    apply sum_bij' (fun p _ => R.symm p) (fun p _ => R p)
    · intro p hp
      exact (hs _).mpr (by simpa using hp)
    · exact fun p hp => (hs p).mp hp
    · intros; simp
    · intros; simp
    · intros; rfl
  simp_rw [← hc,sum_add_distrib,he,twice]

/-- Side differences give exactly the conservation equations. -/
theorem potentials :
    KleinFlow R ↔ ∃ (z : E → Tint) (c : E × Bool → Tint),
      (∀ e, z e ≠ 0) ∧ ∀ p, c p + c (R.symm p) = z p.1 := by
  constructor
  · rintro ⟨z,hn,hz⟩
    obtain ⟨a,ha⟩ := integrate_bit R (fun p => (z p.1).1) (by
      intro S hs
      simpa [Prod.fst_sum] using congrArg Prod.fst (hz S hs))
    obtain ⟨b,hb⟩ := integrate_bit R (fun p => (z p.1).2) (by
      intro S hs
      simpa [Prod.snd_sum] using congrArg Prod.snd (hz S hs))
    exact ⟨z,fun p => (a p,b p),hn,fun p => Prod.ext (ha p) (hb p)⟩
  rintro ⟨z,c,hn,hc⟩
  exact ⟨z,hn,conserved hc⟩

variable {f : Fin 3 → E × Bool → ℕ}

omit [Fintype E] in
private theorem quota_ne (h : OddQuota (k := 1) R f) (e : E) (i j : Fin 3) (hij : i ≠ j) :
    ((∑ p ∈ side R (e,false), f i p : ℕ) : ZMod 2) ≠ 0 ∨
    ((∑ p ∈ side R (e,false), f j p : ℕ) : ZMod 2) ≠ 0 := by
  by_contra! hn
  rw [ZMod.eq_zero_iff_even,ZMod.eq_zero_iff_even] at hn
  let S := univ.filter fun r : Fin 3 => Odd (∑ p ∈ side R (e,false), f r p)
  have hs : 2 ≤ S.card := h e
  obtain ⟨s,hi,hj⟩ := third i j hij
  have hu : S ⊆ {s} := by
    intro r hr
    have ho := (mem_filter.mp hr).2
    rcases one_of i j s hij hi hj r with rfl | rfl | rfl
    · exact (Nat.not_even_iff_odd.mpr ho hn.1).elim
    · exact (Nat.not_even_iff_odd.mpr ho hn.2).elim
    simp
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (hs.trans ((card_le_card hu).trans (by simp)))

/-- Read a two-bit flow from any two different rows. Its first bit
records the parity of the specified row at every port. -/
theorem read_rows (hR : ∀ p, p.1 ≠ (R p).1) (hf : SplitRows (k := 1) R 2 f)
    (i j : Fin 3) (hij : i ≠ j) :
    ∃ z : E → Tint, (∀ e, z e ≠ 0) ∧
      (∀ S : Finset (E × Bool), (∀ p, p ∈ S ↔ R p ∈ S) → ∑ p ∈ S, z p.1 = 0) ∧
      ∀ p, (f i p : ZMod 2) + f i (R.symm p) = (z p.1).1 := by
  obtain ⟨he,ho,_⟩ := hf
  let z (j : Fin 3) (e : E) : ZMod 2 := ∑ p ∈ side R (e,false), f j p
  have hh (j : Fin 3) (p : E × Bool) :
      (f j p : ZMod 2) + f j (R.symm p) = z j p.1 := by
    rcases p with ⟨e,b⟩
    have hz : z j e = ((∑ p ∈ side R (e,false), f j p : ℕ) : ZMod 2) := by simp [z]
    rw [← Nat.cast_add,← side_sum_symm hR]
    cases b
    · exact hz.symm
    have hm := he j e
    obtain ⟨_,_,hd,hu,_⟩ := split hR e
    rw [← hu,sum_union hd,← ZMod.eq_zero_iff_even,Nat.cast_add] at hm
    exact ((show ∀ a b : ZMod 2, a + b = 0 → b = a by decide) _ _ hm).trans hz.symm
  let v := fun e => (z i e,z j e)
  let a := fun p => ((f i p,f j p) : Tint)
  have hc (p) : a p + a (R.symm p) = v p.1 :=
    Prod.ext (hh i p) (hh j p)
  refine ⟨v,?_,conserved (c := a) hc,hh i⟩
  intro e hv
  rcases quota_ne ho e i j hij with h | h
  · exact h (by simpa [v,z] using congrArg Prod.fst hv)
  exact h (by simpa [v,z] using congrArg Prod.snd hv)

/-- Two of the three rows suffice to read a nonzero path value.
This direction has no condition on cycle size or number. -/
theorem necessary (hR : ∀ p, p.1 ≠ (R p).1) (hs : SplitCover R 1) : KleinFlow R := by
  obtain ⟨_,hf⟩ := hs
  obtain ⟨z,hz,hc,_⟩ := read_rows hR hf 0 1 (by decide)
  exact ⟨z,hz,hc⟩

#print axioms necessary

private theorem even_side (a c : Tint) (b d r : Fin 3) (hn : a + c ≠ 0) :
    Even (useSide a b r + useSide c d r) ↔ a + c = color r := by
  have he (v : Tint) (w : Fin 3) : Even (useSide v w r) ↔ v = 0 ∨ v = color r := by
    unfold useSide
    split_ifs <;> simp_all [Nat.even_iff]
  rw [Nat.even_add,he,he]
  exact (show ∀ a c : Tint, ∀ r, a + c ≠ 0 →
    ((a = 0 ∨ a = color r ↔ c = 0 ∨ c = color r) ↔ a + c = color r) by decide) a c r hn

/-- Read the three rows from side colors with the given nonzero differences. -/
theorem realize (hR : ∀ p, p.1 ≠ (R p).1) {z : E → Tint} (hz : ∀ e, z e ≠ 0)
    (c : E × Bool → Tint) (hc : ∀ p, c p + c (R.symm p) = z p.1)
    (b : E × Bool → Fin 3)
    (hc' : ∀ (r : Fin 3) (g : E → Bool), (∀ p, 0 < useSide (c p) (b p) r →
      g p.1 = g (R p).1) → ∀ u v, g u = g v) :
    SplitCover R 1 := by
  let F (r : Fin 3) (p) := useSide (c p) (b p) r
  have he (r : Fin 3) (p) : Even (∑ l ∈ side R p, F r l) ↔ z p.1 = color r := by
    rw [side_sum_symm hR,← hc p]
    exact even_side _ _ _ _ _ (by rw [hc]; exact hz _)
  refine ⟨F,?_,?_,?_,fun r p => use_le _ _ _,fun p => (side_total (c p) (b p)).le⟩
  · intro r e
    obtain ⟨_,_,hd,hu,_⟩ := split hR e
    rw [← hu,sum_union hd,Nat.even_add,he,he]
  · intro e
    obtain ⟨r,hr⟩ := (all_colors (z e)).resolve_left (hz e)
    change 2 ≤ (univ.filter fun j : Fin 3 => Odd (∑ l ∈ side R (e,false), F j l)).card
    simp only [← Nat.not_even_iff_odd,he,← hr,color_inj.eq_iff]
    exact (show ∀ r : Fin 3, 2 ≤ (univ.filter fun j => r ≠ j).card by decide) r
  intro r g hg
  exact hc' r g (fun p hp => hg p (mem_filter.mpr ⟨mem_univ _,hp⟩))

#print axioms realize

end Klein
end RailBridge.CapWord
