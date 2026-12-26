import ClusterOrder
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A cyclic order with short steps on a finite grid

In one coordinate visit the even sites in order and return by the odd sites.
Use the next coordinate once per cycle of the first. The maximum length
of a step is two in each dimension, also at the last step.
-/

namespace RailBridge.Layers
open Finset
noncomputable section

private def foldCoord {n : ℕ} (x : Fin n) : ℕ :=
  min (2 * x.val) (2 * (n - 1 - x.val) + 1)

private theorem fold_step {n : ℕ} (x : Fin n) :
    Nat.dist (foldCoord x) (foldCoord (finRotate n x)) ≤ 2 := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ m =>
    simp only [foldCoord,coe_finRotate,Nat.dist,Fin.ext_iff,Fin.val_last]
    split <;> omega

private theorem short_cycle (n : ℕ) (hn : 2 ≤ n) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, Nat.dist i.val (σ i).val ≤ 2) ∧
      ∀ f : Fin n → Bool, (∀ i, f i = f (σ i)) → ∀ i j, f i = f j := by
  let d : Fin n → Fin n := fun i => ⟨foldCoord i,by unfold foldCoord; omega⟩
  have hi : Function.Injective d := by
    intro i j h
    have ht := congrArg Fin.val h
    simp only [d,foldCoord] at ht
    omega
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective d (Finite.injective_iff_bijective.mp hi)
  let σ := e.symm.trans ((finRotate n).trans e)
  have he (i) : σ (e i) = e (finRotate n i) := by simp [σ]
  refine ⟨σ,fun i => ?_,fun f h => ?_⟩
  · obtain ⟨j,rfl⟩ := e.surjective i
    rw [he]
    exact fold_step j
  have hc := fin_rotate_constant hn (f ∘ e) (fun i => by
    simp only [Function.comp_apply]
    exact (h (e i)).trans (congrArg f (he i)))
  intro i j
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  exact hc a b

private def carry {I J : Type} [DecidableEq I] (σ : Equiv.Perm I)
    (τ : Equiv.Perm J) (a : I) : Equiv.Perm (I × J) where
  toFun p := (σ p.1,if p.1 = a then τ p.2 else p.2)
  invFun p := (σ.symm p.1,if σ.symm p.1 = a then τ.symm p.2 else p.2)
  left_inv p := by rcases p with ⟨i,j⟩; by_cases h : i = a <;> simp [h]
  right_inv p := by
    obtain ⟨i,j⟩ := p
    obtain ⟨i,rfl⟩ := σ.surjective i
    by_cases h : i = a <;> simp [h]

private theorem carry_constant {I J : Type} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (τ : Equiv.Perm J) (a : I)
    (hσ : ∀ f : I → Bool, (∀ i, f i = f (σ i)) → ∀ i j, f i = f j)
    (hτ : ∀ f : J → Bool, (∀ i, f i = f (τ i)) → ∀ i j, f i = f j)
    (f : I × J → Bool) (h : ∀ p, f p = f (carry σ τ a p)) :
    ∀ i j, f i = f j := by
  have hcol (j : J) : ∀ i i', f (i,j) = f (i',j) := by
    apply hσ (fun i => f (i,j))
    intro i
    by_cases hi : i = a
    · subst i
      let g (i : I) := (f (i,j)).toNat
      have ht := Equiv.sum_comp σ g
      rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ g (mem_univ a)] at ht
      have he : ∑ i ∈ univ.erase a, g (σ i) = ∑ i ∈ univ.erase a, g i := by
        apply sum_congr rfl
        intro i hi
        have hf : f (i,j) = f (σ i,j) := by simpa [carry,(mem_erase.mp hi).1] using h (i,j)
        simp [g,hf]
      rw [he] at ht
      have hh : (f (σ a,j)).toNat = (f (a,j)).toNat := Nat.add_right_cancel ht
      exact (show ∀ x y : Bool, y.toNat = x.toNat → x = y by decide) _ _ hh
    simpa [carry,hi] using h (i,j)
  have hrow := hτ (fun j => f (a,j)) (fun j => by
    have hs : f (a,j) = f (σ a,τ j) := by simpa [carry] using h (a,j)
    exact hs.trans (hcol _ _ _))
  intro p q
  exact (hcol p.2 p.1 a).trans ((hrow p.2 q.2).trans (hcol q.2 a q.1))

theorem grid_cycle {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∃ σ : Equiv.Perm (Fin k → Fin n), (∀ i j, Nat.dist (i j).val (σ i j).val ≤ 2) ∧
      (∀ j : Fin k, j.val = 0 → ∀ i, i j ≠ σ i j) ∧
      ∀ f : (Fin k → Fin n) → Bool, (∀ i, f i = f (σ i)) → ∀ i j, f i = f j := by
  induction k with
  | zero =>
    refine ⟨Equiv.refl _,fun _ j => Fin.elim0 j,fun j => Fin.elim0 j,fun f _ i j => ?_⟩
    exact congrArg f (Subsingleton.elim i j)
  | succ k ih =>
    obtain ⟨σ,hd,hs⟩ := short_cycle n hn
    obtain ⟨τ,ht,_,hu⟩ := ih
    let a : Fin n := ⟨0,by omega⟩
    let e := Fin.consEquiv (n := k) (fun _ => Fin n)
    let ρ := carry σ τ a
    let d := e.symm.trans (ρ.trans e)
    have he (p) : d (e p) = e (ρ p) := by simp [d]
    refine ⟨d,?_,?_,?_⟩
    · intro i j
      obtain ⟨⟨b,w⟩,rfl⟩ := e.surjective i
      rw [he]
      cases j using Fin.cases with
      | zero => simpa [e,ρ,carry] using hd b
      | succ j =>
        by_cases hb : b = a
        · simpa [e,ρ,carry,hb] using ht w j
        simp [e,ρ,carry,hb]
    · intro j hj i
      have hz : j = 0 := Fin.ext hj
      subst j
      obtain ⟨⟨b,w⟩,rfl⟩ := e.surjective i
      rw [he]
      suffices b ≠ σ b by simpa [e,ρ,carry] using this
      intro hfix
      let f (u : Fin n) := decide (u = b)
      have heq (u) : f u = f (σ u) := by
        have hiff : σ u = b ↔ u = b := by
          conv => lhs; rhs; rw [hfix]
          exact σ.injective.eq_iff
        simp [f,hiff]
      haveI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp
        (by simpa using hn)
      obtain ⟨u,hu⟩ := exists_ne b
      simpa [f,hu] using hs f heq u b
    intro f h i j
    have hc := carry_constant σ τ a hs hu (f ∘ e) (fun p => by
      simp only [Function.comp_apply]
      exact (h (e p)).trans (congrArg f (he p)))
    obtain ⟨u,rfl⟩ := e.surjective i
    obtain ⟨v,rfl⟩ := e.surjective j
    exact hc u v

#print axioms grid_cycle

end
end RailBridge.Layers
