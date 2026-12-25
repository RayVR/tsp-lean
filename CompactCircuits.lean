import CompactUniformLift

/-!
# A Hamiltonian cycle with a complement of squares

Each visit in the original Euler circuit gives four consecutive vertices.
The remaining edges give two squares between the two visits to each city.
-/

namespace RailBridge.Join

open Finset FractionalCuts

variable {V : Type}

private noncomputable def spot : Bool × Fin 4 ≃ CompactVertex :=
  Equiv.ofBijective (fun (b,i) =>
    if b then ![(1,true),(3,false),(3,true),(1,false)] i
    else ![(0,true),(2,false),(2,true),(0,false)] i) (by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨by unfold Function.Injective; decide, by decide⟩)

private noncomputable def positions (V : Type) : ((V × Bool) × Fin 4) ≃ (Σ _ : V, CompactVertex) :=
  (Equiv.prodAssoc V Bool (Fin 4)).trans
    ((Equiv.prodCongr (Equiv.refl V) spot).trans (Equiv.sigmaEquivProd V CompactVertex).symm)

private def along (R : Equiv.Perm (V × Bool)) : Equiv.Perm ((V × Bool) × Fin 4) where
  toFun p := (if p.2 = 3 then R p.1 else p.1, p.2 + 1)
  invFun p := (if p.2 = 0 then R.symm p.1 else p.1, p.2 + 3)
  left_inv := by
    rintro ⟨p,i⟩
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact Prod.ext (R.symm_apply_apply p) rfl
  right_inv := by
    rintro ⟨p,i⟩
    fin_cases i
    · exact Prod.ext (R.apply_symm_apply p) rfl
    · rfl
    · rfl
    · rfl

private def across (V : Type) : Equiv.Perm ((V × Bool) × Fin 4) :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.refl V) (Equiv.swap true false)) (finRotate 4)

private theorem visit_cycle {R : Equiv.Perm (V × Bool)}
    (hR : ∀ g : V × Bool → Bool, (∀ p, g p = g (R p)) → ∀ p q, g p = g q)
    (f : (V × Bool) × Fin 4 → Bool) (hf : ∀ p, f p = f (along R p)) :
    ∀ p q, f p = f q := by
  have h (p : V × Bool) (i : Fin 4) : f (p,0) = f (p,i) := by
    fin_cases i
    · rfl
    · exact hf (p,0)
    · exact (hf (p,0)).trans (hf (p,1))
    · exact (hf (p,0)).trans ((hf (p,1)).trans (hf (p,2)))
  have hc := hR (fun p => f (p,0)) (fun p => (h p 3).trans (hf (p,3)))
  exact fun p q => (h p.1 p.2).symm.trans ((hc p.1 q.1).trans (h q.1 q.2))

private theorem square_period (u : (V × Bool) × Fin 4) :
    across V (across V (across V (across V u))) = u ∧ across V (across V u) ≠ u := by
  rcases u with ⟨⟨v,b⟩,i⟩
  have hi : ∀ j, finRotate 4 (finRotate 4 j) ≠ j := by decide
  refine ⟨?_,fun h => hi i (congrArg Prod.snd h)⟩
  cases b <;> fin_cases i <;> rfl

private theorem inside (c : Bool → CompactVertex → CompactVertex → ℝ)
    (hs : ∀ a i j, c a i j = c a j i) :
    (∑ e, c (visitStep e) (compactEdge e).1 (compactEdge e).2) =
    ∑ b : Bool, (c true (spot (b,0)) (spot (b,1)) + c true (spot (b,1)) (spot (b,2)) +
      c true (spot (b,2)) (spot (b,3)) + ∑ i : Fin 4, c false (spot (b,i)) (spot (!b,i+1))) := by
  have hi : ∀ i : Fin 4, i + 1 = ![1,2,3,0] i := by decide
  simp only [Fintype.sum_bool,Fin.sum_univ_four,hi]
  have hv : ∀ i, visitStep i = ![false,true,false,false,false,true,true,false,true,
      false,false,true,false,true] i := by decide
  norm_num [Fin.sum_univ_succ,compactEdge,hv,spot,Equiv.ofBijective,
    Matrix.cons_val_two,Matrix.cons_val_three,hs]
  ring

private theorem visit_cost (R : Equiv.Perm (V × Bool))
    (t : V × Bool → Fin 4 × Fin 4)
    (ht : ∀ p, t p = (if p.2 then 1 else 0, if (R p).2 then 3 else 2))
    (v : V) (c : Bool → (Σ _ : V, CompactVertex) → (Σ _ : V, CompactVertex) → ℝ)
    (hs : ∀ k i j, c k i j = c k j i) :
    let d := fun p : V × Bool => (p.1, (R p).1)
    let G := expansion d t (fun _ => CompactVertex) (fun _ => Fin 14)
      (fun _ => compactEdge) (fun _ => compactPort)
    let f := fun k i j => c k (positions V i) (positions V j)
    (∑ b : Bool, c true (G (.inl (v,b))).1 (G (.inl (v,b))).2) +
      (∑ e : Fin 14, c (visitStep e) (G (.inr ⟨v,e⟩)).1 (G (.inr ⟨v,e⟩)).2) =
    ∑ b : Bool, ∑ i : Fin 4, (f true ((v,b),i) (along R ((v,b),i)) +
      f false ((v,b),i) (across V ((v,b),i))) := by
  intro d G f
  have h (b : Bool) :
      c true (G (.inl (v,b))).1 (G (.inl (v,b))).2 = f true ((v,b),3) (along R ((v,b),3)) := by
    change c true ⟨v,compactPort (t (v,b)).1⟩
      ⟨(R (v,b)).1, compactPort (t (v,b)).2⟩ =
      c true ⟨v,spot (b,3)⟩ ⟨(R (v,b)).1,spot ((R (v,b)).2,0)⟩
    rw [ht]
    cases (R (v,b)).2 <;> cases b <;> rfl
  have ha (b i) : across V ((v,b),i) = ((v,!b),i+1) := by
    cases b <;> fin_cases i <;> rfl
  simp_rw [h]
  let w := fun k i j => c k ⟨v,i⟩ ⟨v,j⟩
  change _ + (∑ e, w (visitStep e) (compactEdge e).1 (compactEdge e).2) = _
  rw [inside w (fun _ _ _ => hs _ _ _),← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [sum_add_distrib,Fin.sum_univ_four]
  simp_rw [ha]
  rw [← add_assoc,add_comm (f true _ _)]
  rfl

/-- The support is the disjoint union of one Hamiltonian cycle and squares. -/
theorem compact_circuits [Fintype V] [DecidableEq V] {R : Equiv.Perm (V × Bool)}
    (hR : ∀ g : V × Bool → Bool, (∀ p, g p = g (R p)) → ∀ p q, g p = g q)
    {t : V × Bool → Fin 4 × Fin 4}
    (ht : ∀ p, t p = (if p.2 then 1 else 0, if (R p).2 then 3 else 2)) :
    let G := expansion (fun p : V × Bool => (p.1,(R p).1)) t
      (fun _ => CompactVertex) (fun _ => Fin 14) (fun _ => compactEdge) (fun _ => compactPort)
    ∃ (H S : Equiv.Perm (Σ _ : V, CompactVertex)) (a : (Σ _ : V, CompactVertex) → Fin 4),
      (∀ f : (Σ _ : V, CompactVertex) → Bool, (∀ u, f u = f (H u)) → ∀ u v, f u = f v) ∧
      (∀ u, S (S (S (S u))) = u ∧ S (S u) ≠ u) ∧
      (∀ u, a (H u) = a u + 1 ∧ a (S u) = a u + 1 ∧
        (S u).1 = u.1 ∧ (a u ≠ 3 → (H u).1 = u.1)) ∧
      ∀ c : Bool → (Σ _ : V, CompactVertex) → (Σ _ : V, CompactVertex) → ℝ,
        (∀ k i j, c k i j = c k j i) →
        (∑ x, c (Sum.elim (fun _ => true) (fun p => visitStep p.2) x) (G x).1 (G x).2) =
          ∑ u, (c true u (H u) + c false u (S u)) := by
  intro G
  let e := positions V
  refine ⟨e.permCongr (along R), e.permCongr (across V),
    fun u => (e.symm u).2, ?_, ?_, ?_, ?_⟩
  · intro f hf u v
    have h (p) : f (e p) = f (e (along R p)) := by
      simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply] using hf (e p)
    simpa only [Equiv.apply_symm_apply] using visit_cycle hR (fun i => f (e i)) h (e.symm u) (e.symm v)
  · intro u
    obtain ⟨p,rfl⟩ := e.surjective u
    simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,ne_eq,e.injective.eq_iff]
    exact square_period p
  · intro u
    obtain ⟨⟨p,i⟩,rfl⟩ := e.surjective u
    simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    refine ⟨rfl,?_,rfl,fun h => ?_⟩
    · fin_cases i <;> rfl
    change (if i = 3 then R p else p).1 = p.1
    rw [if_neg h]
  intro c hs
  rw [← e.sum_comp (fun u =>
    c true u (e.permCongr (along R) u) + c false u (e.permCongr (across V) u))]
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,
    Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun v _ => visit_cost R t ht v c hs)

#print axioms compact_circuits

end RailBridge.Join
