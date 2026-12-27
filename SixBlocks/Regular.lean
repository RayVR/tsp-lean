import SixBlocks.TestPairs
import FourComplements
import SixBlocks.PortCuts

/-!
# Degrees and simplicity after assembly

Each port contributes one incidence at its city. This count also
applies when two or more ports use the same city.
Distinct ports suffice to preserve simplicity.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B E W F : Type} [Fintype B] [Fintype E] [Fintype W] [Fintype F]
    {a : B × Hub ≃ E × Bool} {d : F → W × W} {t : Hub → W}

omit [Fintype B] [Fintype E] [Fintype W] [Fintype F] in
theorem assembly_loopless (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (hl : ∀ e, (d e).1 ≠ (d e).2) (t : Hub → W) :
    ∀ e, (assembly a d t e).1 ≠ (assembly a d t e).2 := by
  rintro (⟨i,e⟩|e)
  · simp [assembly,hl]
  exact fun h => baseSix_loopless hd e (congrArg Prod.fst h)

omit [Fintype B] [Fintype E] [Fintype W] [Fintype F] in
theorem assembly_simple (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (hi : Function.Injective (fun e => s((d e).1,(d e).2))) (ht : Function.Injective t) :
    Function.Injective (fun e => s((assembly a d t e).1,(assembly a d t e).2)) := by
  have hp : Function.Injective (attach (B := B) t) := by
    intro u v h
    simp only [attach,Prod.mk.injEq] at h
    exact Prod.ext h.1 (ht h.2)
  have hx (e : E) (i : B) (p q : W) :
      s((i,p),(i,q)) ≠ s(attach t (a.symm (e,false)),attach t (a.symm (e,true))) := by
    intro h
    apply baseSix_loopless hd e
    simp only [Sym2.eq_iff,attach,Prod.mk.injEq] at h
    unfold baseSix
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact h₁.1.symm.trans h₂.1
    exact h₂.1.symm.trans h₁.1
  rintro (⟨i,e⟩|e) (⟨j,k⟩|k) h
  · simp only [assembly,Sym2.eq_iff,Prod.mk.injEq] at h
    have he : e = k := hi (Sym2.eq_iff.mpr (by tauto))
    have hij : i = j := by tauto
    rw [he,hij]
  · exact (hx k i _ _ h).elim
  · exact (hx e j _ _ h.symm).elim
  rcases Sym2.eq_iff.mp h with h|h
  · exact congrArg Sum.inr (congrArg Prod.fst (a.symm.injective (hp h.1)))
  exact congrArg Sum.inr (congrArg Prod.fst (a.symm.injective (hp h.1)))

theorem assembly_regular [DecidableEq W] (a : B × Hub ≃ E × Bool)
    (hr : ∀ v, incidences d t (fun _ => true) (fun _ => true) true v = 4)
    (q : B × W → ℕ) :
    (∑ e, (q (assembly a d t e).1 + q (assembly a d t e).2)) = 4 * ∑ v, q v := by
  have h := ends_sum a (fun w => q (attach t w))
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,assembly]
  rw [h,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hu := evaluation d t (fun _ => true) (fun _ => true) true (fun v => q (i,v))
  simpa [hr,color,← mul_sum,attach] using hu.symm

#print axioms assembly_loopless
#print axioms assembly_simple
#print axioms assembly_regular

section

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    {g : D → V × V} {I : Type} [Fintype I] {c : ℕ}

/-- A two-edge cut needs four uses per pair, but the two edges
together supply at most two uses per pair and four per repair allowance. -/
theorem repaired_cuts {S Z : I × Bool → Finset D} (hk : 2 * c < Fintype.card I)
    (hr : EvenState g univ)
    (he : ∀ j, EvenState g (S j)) (hc : ∀ j, Connected g (S j ∪ Z j))
    (hS : ∀ e, copies S e = Fintype.card I) (hZ : ∀ e, copies Z e ≤ c)
    (f : V → Bool) (hf : PathSubtour.Nonconstant f) : 4 ≤ boundary g f := by
  let U := univ.filter fun v => f v = true
  have hb : (border g U).card = boundary g f := by rw [card_border_boundary]; simp [U]
  have hn : U.Nonempty ∧ U ≠ univ := by
    obtain ⟨v,w,hvw⟩ := hf
    cases hv : f v <;> cases hw : f w <;> simp_all only [ne_eq,not_true_eq_false]
    · exact ⟨⟨w,by simp [U,hw]⟩,fun h => (show v ∉ U by simp [U,hv]) (h ▸ mem_univ _)⟩
    exact ⟨⟨v,by simp [U,hv]⟩,fun h => (show w ∉ U by simp [U,hw]) (h ▸ mem_univ _)⟩
  let P := border g U
  have ha (j) : 2 ≤ (S j ∩ P).card + 2 * (Z j ∩ P).card := by
    have hp : 0 < ((S j ∪ Z j) ∩ P).card := connected_border_pos (hc j) U hn.1 hn.2
    rw [union_inter_distrib_right] at hp
    have := card_union_le (S j ∩ P) (Z j ∩ P)
    have h := Nat.even_iff.mp (even_inter_border (he j) U)
    change (S j ∩ P).card % 2 = 0 at h
    omega
  have hs := sum_le_sum (s := univ) fun j _ => ha j
  rw [sum_add_distrib,← mul_sum,← copies_sum,← copies_sum] at hs
  have hz : (∑ e ∈ P, copies Z e) ≤ P.card * c :=
    (sum_le_sum fun e _ => hZ e).trans (by simp)
  simp only [hS,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,
    smul_eq_mul] at hs
  have hp : Even P.card := even_border hr U
  rw [← hb]
  change 4 ≤ P.card
  apply le_of_not_gt
  intro h
  have hp' := Nat.even_iff.mp hp
  have h₂ : P.card ≤ 2 := by omega
  have := Nat.mul_le_mul_right (Fintype.card I) h₂
  have := Nat.mul_le_mul_right c h₂
  omega

open FractionalCuts

theorem repaired_feasible {p : I → D → Bool} {Z : I × Bool → Finset D}
    (he : ∀ j b, EvenState g (color (p j) b))
    (hc : ∀ j, Connected g (color (p j.1) j.2 ∪ Z j))
    (hZ : ∀ e, copies Z e ≤ c) (hk : 2 * c < Fintype.card I)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : ∀ f : V → ℕ, (∑ e, (f (g e).1 + f (g e).2)) = 4 * ∑ v, f v) :
    SubtourFeasible (graphPoint 4 g) := by
  refine graphPoint_feasible 4 (by decide) _ hl hr
    (repaired_cuts (S := fun i => color (p i.1) i.2) hk ?_ (fun _ => he _ _)
      hc (pair_count p) hZ)
  intro f
  have h' := congrArg (Nat.cast : ℕ → ZMod 2) (hr fun v => (f v).val)
  push_cast at h'
  simpa only [ZMod.natCast_zmod_val,show (4 : ZMod 2) = 0 by decide,zero_mul] using h'

#print axioms repaired_cuts
#print axioms repaired_feasible

end

end
end RailBridge.SixBlock
