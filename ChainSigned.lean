import ChainProduct
import ChainBase
import ChainCut
import ChainSquares

/-!
The involution has three fixed points on each side.
The moments of the free chains satisfy all signed tests through a linear number of levels.
One new vertex at one end increases the dimension by one.
-/

namespace TerminalChains
open Finset LiftedSubtour StretchRails FractionalCuts

/-- A three-link base with an arbitrary number of vertices above the threshold. -/
theorem signed_base (d h a : ℕ) (hh : 3 ≤ h) (ha : 44*d + 54 ≤ a) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (l : V → Fin 3) (p : V → ℕ)
        (s t : Fin 3 → V) (M : Finset (V × V) → ℝ),
      Fintype.card V = a ∧ (∀ v, p v = 0 ∨ p v = h) ∧
      (∀ i, l (s i) = i ∧ l (t i) = i ∧ p (s i) = 0 ∧ p (t i) = h) ∧
      Signed d M ∧
      (∀ r : ℕ, 4*(97*r+22)^2+5*(97*r+22) ≤ d → SubtourSquares.SubtourSOS r M) ∧
      (∀ i, M {(s i,t i)} = 1) ∧
      (univ.filter fun v => p v = h).card = 22*d+27 ∧
      objective (graphDist h l p) (fun u v => M {(u,v)}) =
        (a : ℝ) + 3 * ((h-1 : ℕ) : ℝ) := by
  induction a, ha using Nat.le_induction with
  | base =>
    let k := 11*d + 12
    obtain ⟨V,iV,eV,τ,hV,hτ,ht⟩ := exists_three_tip_involution k
    have hs := chain_signed (d := d) hτ (sideMoment_empty hτ ht hV)
      (fun S hS => sideMoment_nonneg hτ ht hV (by unfold k; omega))
      (fun S hS => sideMoment_degree hτ ht hV (by unfold k; omega))
      (fun S _ => sideMoment_swap τ k S)
      (fun S _ => sideMoment_diag τ k S)
      (fun S _ => sideMoment_tau hτ k S)
      (conditional_subtour hτ ht hV le_rfl)
    let M := chainMoment τ (sideMoment τ k)
    obtain ⟨hM,hval⟩ := hs
    obtain ⟨l,s,t,hends,hforce,hcost⟩ := geometric_base ht (by omega : 2 ≤ h) M hM _ hval
    have hcount : Fintype.card (Bool × V) = 44*d + 54 := by
      rw [Fintype.card_prod,Fintype.card_bool,hV]
      unfold k
      omega
    rw [hcount] at hcost
    refine ⟨Bool × V,inferInstance,inferInstance,l,(fun u => if u.1 then h else 0),
      s,t,M,hcount,?_,hends,hM,(fun _ h => chain_squares hτ ht hV le_rfl h hM),hforce,?_,hcost⟩
    · intro u
      dsimp only
      split <;> simp
    · simp only [card_filter,Fintype.sum_prod_type,Fintype.sum_bool,Bool.false_eq_true,
        ↓reduceIte,(show 0 ≠ h by omega),sum_const,card_univ,smul_eq_mul,hV,k]
      omega
  | succ a ha ih =>
    obtain ⟨V,iV,eV,l,p,s,t,M,hcard,hbase,hends,hM,hsq,hforce,hendcount,hcost⟩ := ih
    let L : Option V → Fin 3 := fun u => u.elim 2 l
    let P : Option V → ℕ := fun u => u.elim 0 p
    let S := fun i => if i = 2 then none else some (s i)
    have hne : s 2 ≠ t 2 := by
      intro e
      have h0 := (hends 2).2.2.1
      rw [e,(hends 2).2.2.2] at h0
      omega
    obtain ⟨N,hN,hmat,hdet⟩ := SubdivideSA.exists_subdivision hM hne (hforce 2)
    have hsqN (r : ℕ) (hr : 4*(97*r+22)^2+5*(97*r+22) ≤ d) :
        SubtourSquares.SubtourSOS r N := by
      rw [hdet]
      exact SubdivideSOS.subtourSOS_moment (hsq r hr) hne
        (SubdivideSOS.fixed_of_one (hsq r hr) (hforce 2))
    refine ⟨Option V,inferInstance,inferInstance,L,P,S,(fun i => some (t i)),N,
      by simp [hcard],?_,?_,hN,hsqN,?_,?_,?_⟩
    · rintro (_|x)
      · exact Or.inl rfl
      exact hbase x
    · intro i
      by_cases hi : i = 2
      · subst i
        exact ⟨rfl,(hends 2).2.1,rfl,(hends 2).2.2.2⟩
      simp only [S,if_neg hi]
      exact hends i
    · intro i
      have hv := congrFun (congrFun hmat (S i)) (some (t i))
      rw [hv]
      by_cases hi : i = 2
      · simp [S,hi,SubdivideSA.matrix]
      have hn : s i ≠ s 2 := fun e => hi ((hends i).1.symm.trans ((congrArg l e).trans (hends 2).1))
      have hn' : s i ≠ t 2 := fun e =>
        hi ((hends i).1.symm.trans ((congrArg l e).trans (hends 2).2.1))
      simp [S,hi,SubdivideSA.matrix,hn,hn',hforce]
    · refine Eq.trans ?_ hendcount
      simp only [card_filter,Fintype.sum_option,P,Option.elim,(show 0 ≠ h by omega),
        ↓reduceIte,zero_add,add_zero]
    · rw [hmat]
      have hrev := (hM.base.symm (t 2) (s 2)).trans (hforce 2)
      refine (objective_matrix (δ := 1) hne (graphDist h l p) (graphDist h L P)
        ?_ ?_ ?_ _ (hforce 2) hrev).trans ?_
      · intro u v
        simp [graphDist,ThetaMetric.dist,L,P]
      · intro u v
        unfold graphDist
        by_cases he : u = v
        · subst v
          simp
        rw [if_neg he,if_neg (Ne.symm he),ThetaMetric.dist_symm]
      · obtain ⟨hs,ht,hps,hpt⟩ := hends 2
        simp [graphDist,L,P,ThetaMetric.dist,hs,ht,hps,hpt,hne,add_comm]
      · rw [hcost,Nat.cast_add,Nat.cast_one]
        ring

#print axioms signed_base

end TerminalChains
