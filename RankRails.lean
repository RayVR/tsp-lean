import ProjectColors
import MarkedSplitCover
import SplitMetric
import CompactExact

/-!
# A doubled path for each pair of ports

Replace each label by a path with two edges on each step.
The graph is the projection of a simple bipartite graph.
A color law on the large graph gives one on these paths with the same probabilities.
-/

namespace RailBridge.Subdivision
open Finset FractionalCuts Paired RailMixture
noncomputable section

variable {I : Type} {n : ℕ} {R : Equiv.Perm (I × Bool)}

/-- Each port has one edge to its successor. Each step has two copies. -/
def doubleRail (R : Equiv.Perm (I × Bool)) (n : ℕ) :
    (I × Bool) ⊕ (I × Fin n × Bool) → City I n × City I n :=
  Sum.elim (fun a => (tip n a, tip n (R a)))
    (fun a => ((a.1,a.2.1.castSucc),(a.1,a.2.1.succ)))

theorem doubleRail_loopless (hR : ∀ a, a.1 ≠ (R a).1) (n : ℕ) :
    ∀ a, (doubleRail R n a).1 ≠ (doubleRail R n a).2 := by
  rintro (a|⟨i,k,b⟩) h
  · exact hR a (congrArg (fun w : City I n => w.1) h)
  have hh : k.castSucc = k.succ := congrArg Prod.snd h
  have := congrArg Fin.val hh
  simp at this

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem Value.double_sum {r : City I n} {x : City I n → City I n → ℝ}
    (hv : Value r R x) (c : City I n → City I n → ℝ) (hs : ∀ u v, c u v = c v u) :
    2 * objective c x = ∑ e, c (doubleRail R n e).1 (doubleRail R n e).2 := by
  rw [hv c hs,Fintype.sum_sum_type]
  simp only [portSum,portCity_rails,doubleRail,Sum.elim_inl,Sum.elim_inr]
  have hsum :
      (∑ a : I × Fin n × Bool, c (a.1,a.2.1.castSucc) (a.1,a.2.1.succ)) =
      2 * ∑ i, line c (rails n i) := by
    simp only [rails,line_ofFn,Fintype.sum_prod_type,Fintype.sum_bool,two_mul,sum_add_distrib]
  rw [hsum]
  ring

/-- The external edges above the doubled paths have the given multiplicities.
The graph has eight vertices for each position on each path. -/
theorem bipartite_rails [Nonempty I] (hn : 2 ≤ n)
    (hR : ∀ a, a.1 ≠ (R a).1)
    (h4 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun a => f a.1 ≠ f (R a).1).card) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (Q : Equiv.Perm (W × Bool))
        (π : W → City I n) (j : (I × Bool) ⊕ (I × Fin n × Bool) → W × Bool),
      Fintype.card W = 8 * (Fintype.card I * (n+1)) ∧
      (∀ e, e.1 ≠ (Q e).1) ∧ Function.Injective (fun e => s(e.1,(Q e).1)) ∧
      (∃ z : W → Bool, ∀ e, z e.1 ≠ z (Q e).1) ∧
      (∀ f : W → Bool, PathSubtour.Nonconstant f →
        4 ≤ (univ.filter fun e => f e.1 ≠ f (Q e).1).card) ∧
      Function.Surjective π ∧ Function.Injective j ∧
      (∀ a, s(π (j a).1, π (Q (j a)).1) = s((doubleRail R n a).1,(doubleRail R n a).2)) ∧
      ∀ e, π e.1 = π (Q e).1 ∨ ∃ a, j a = e := by
  classical
  obtain ⟨r⟩ : Nonempty (City I n) := inferInstance
  obtain ⟨x,hx,hv⟩ := uniform_rail_point (n := n) (by omega) r R hR h4
  obtain ⟨W,hW,dW,π,y,z,hc,hπ,hy,hu,hb,_,hpush,_⟩ :=
    Join.compact_walk_iff (rail_card r hn) hx (uniform_rail_half hn hx hv)
  letI : Fintype W := hW
  letI : DecidableEq W := dW
  letI : Nonempty W := ⟨(hπ r).choose⟩
  have hd (u v) : ∃ m : ℕ, (2 : ℝ) * y u v = m := by
    rcases hu u v with h|h
    · exact ⟨0, by norm_num [h]⟩
    exact ⟨1, by norm_num [h]⟩
  obtain ⟨Q,hQ,_,hval⟩ := half_support_single_rotation hy hd
  obtain ⟨hc4,hi,hb'⟩ := rotation_support hy hu z hb Q hQ hval
  obtain ⟨j,hj,he,hall⟩ := external_edges (π := π) (g := fun e => (e.1,(Q e).1))
    (doubleRail_loopless hR n) (by
      intro c hs hz
      have ht := hpush c hs hz
      rw [hval _ (fun u v => hs _ _)] at ht
      rw [← hv.double_sum c hs,← ht]
      dsimp only
      ring)
  exact ⟨W,hW,dW,Q,π,j,by simpa [City] using hc,hQ,hi,⟨z,hb'⟩,hc4,hπ,hj,he,hall⟩

#print axioms bipartite_rails

/-- At each step the two colors differ if and only if the two port colors differ. -/
theorem step_colors {x : (I × Bool) ⊕ (I × Fin n × Bool) → Bool}
    (hx : Parity (doubleRail R n) x) (i : I) (k : Fin n) :
    x (.inr (i,k,false)) = x (.inr (i,k,true)) ↔
      x (.inl (i,false)) = x (.inl (R.symm (i,false))) := by
  let f : City I n → ZMod 2 := fun v => if v.1 = i ∧ v.2.val ≤ k.val then 1 else 0
  have hp (a : I × Bool) : f (tip n a) = if a = (i,false) then 1 else 0 := by
    rcases a with ⟨j,b⟩
    cases b <;> simp [tip,f,not_le.mpr k.isLt]
  have hq (j : I) (l : Fin n) :
      f (j,l.castSucc) - f (j,l.succ) = if j = i ∧ l = k then 1 else 0 := by
    by_cases hi : j = i
    · by_cases hk : l = k
      · simp [f,hi,hk]
      rcases lt_or_gt_of_ne hk with hh|hh
      · simp [f,hi,hk,Nat.le_of_lt hh,show l.val + 1 ≤ k.val from hh]
      simp [f,hi,hk,not_le.mpr hh,show ¬ l.val + 1 ≤ k.val by omega]
    simp [f,hi]
  have h := hx.binary f
  rw [Fintype.sum_sum_type] at h
  simp only [doubleRail,Sum.elim_inl,Sum.elim_inr,Binary.diff,hp,hq] at h
  have ht (a : I × Bool) : R a = (i,false) ↔ a = R.symm (i,false) := R.apply_eq_iff_eq_symm_apply
  simp only [ht,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
    if_true] at h
  rw [Fintype.sum_prod_type] at h
  have hr : (∑ j : I, ∑ a : Fin n × Bool, if j = i ∧ a.1 = k then
      ((x (.inr (j,a))).toNat : ZMod 2) else 0) =
      (x (.inr (i,k,true))).toNat + (x (.inr (i,k,false))).toNat := by
    rw [sum_eq_single i]
    · simp [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
    · intro j _ hj
      simp [hj]
    simp
  rw [hr] at h
  exact (show ∀ a b c d : Bool,
    (a.toNat : ZMod 2) - b.toNat + (c.toNat + d.toNat) = 0 →
    (d = c ↔ a = b) by decide) _ _ _ _ h

#print axioms step_colors

end
end RailBridge.Subdivision
