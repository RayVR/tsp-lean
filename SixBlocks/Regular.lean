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
  have h := local_sum a d t (fun _ => true) (fun _ _ => true) true q
  have he : color (paint (fun _ : E => true) (fun _ : B => fun _ : F => true)) true = univ := by
    ext u
    cases u <;> simp [color,paint]
  rw [he] at h
  rw [h,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hu := evaluation d t (fun _ => true) (fun _ => true) true (fun v => q (i,v))
  simpa only [hr,← mul_sum] using hu.symm

#print axioms assembly_loopless
#print axioms assembly_simple
#print axioms assembly_regular

section

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    {g : D → V × V} {k : ℕ}

/-- A two-edge cut needs four uses per pair, but the two edges
together can supply at most two uses per pair plus four extra copies. -/
theorem repaired_cuts {S Z : Fin k × Bool → Finset D} (hk : 3 ≤ k)
    (hr : EvenState g univ)
    (he : ∀ j, EvenState g (S j)) (hc : ∀ j, Connected g (S j ∪ Z j))
    (hS : ∀ e, copies S e = k) (hZ : ∀ e, copies Z e ≤ 1)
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
  have hz : (∑ e ∈ P, copies Z e) ≤ P.card :=
    (sum_le_sum fun e _ => hZ e).trans (by simp)
  simp only [hS,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    smul_eq_mul] at hs
  have hp : Even P.card := even_border hr U
  rw [← hb]
  change 4 ≤ P.card
  apply le_of_not_gt
  intro h
  have hp' := Nat.even_iff.mp hp
  have := Nat.mul_le_mul_right k (show P.card ≤ 2 by omega)
  omega

end

variable [DecidableEq B] [DecidableEq W] [DecidableEq E] [DecidableEq F]

open FractionalCuts

theorem Choices.feasible [Nontrivial B] {k : ℕ} (hc : Choices d t k) (hk : 3 ≤ k)
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hl : ∀ e, (d e).1 ≠ (d e).2)
    (hr : ∀ v, incidences d t (fun _ => true) (fun _ => true) true v = 4) :
    SubtourFeasible (graphPoint 4 (assembly a d t)) := by
  obtain ⟨S,Z,he,hc,hS,hZ⟩ := hc.rows hd h6
  have hr' := assembly_regular a hr
  refine graphPoint_feasible 4 (by decide) _ (assembly_loopless hd hl t) hr'
    (repaired_cuts hk ?_ he hc hS (fun e => (hZ e).trans ?_))
  · intro f
    have h := congrArg (Nat.cast : ℕ → ZMod 2) (hr' fun v => (f v).val)
    push_cast at h
    simpa only [ZMod.natCast_zmod_val,show (4 : ZMod 2) = 0 by decide,zero_mul] using h
  cases e <;> simp

#print axioms repaired_cuts
#print axioms Choices.feasible

end
end RailBridge.SixBlock
