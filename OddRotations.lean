import TripleStep
import BalancedParity

/-!
# A parity obstruction to one cycle

Each permitted successor comes from one of two permutations.
If the first and the relative permutation have odd order, each choice
that is a permutation has positive sign. Subdivision enforces direction.
-/

namespace RailBridge.Lanes
open Finset Equiv Equiv.Perm
noncomputable section
local notation "𝔽" => ZMod 2

variable {V : Type} {P Q R : Perm V}

private theorem selected_power (h : Choice 1 Q R) {k : ℕ} (hq : Q ^ k = 1) :
    R ^ k = 1 := by
  apply Perm.ext
  intro v
  by_cases hv : R v = v
  · have he (n : ℕ) : (R^n) v = v := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ',mul_apply,ih,hv]
    exact he k
  have he (n : ℕ) : (R^n) v = (Q^n) v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ha : R ((R^n) v) ≠ (R^n) v := by
        rw [← mul_apply,← pow_succ',pow_succ,mul_apply]
        exact (R^n).injective.ne hv
      rw [pow_succ',pow_succ' Q,mul_apply,mul_apply]
      exact ((h _).resolve_left ha).trans (congrArg Q ih)
  rw [he,hq]

variable [Fintype V] [DecidableEq V]

private theorem sign_of_power {n : ℕ} (hn : Odd n) (hp : P^n = 1) : sign P = 1 := by
  rcases Int.units_eq_one_or (sign P) with h|h
  · exact h
  have he := congrArg sign hp
  rw [map_pow,h,hn.neg_one_pow,map_one] at he
  norm_num at he

theorem choice_sign {n m : ℕ} (hn : Odd n) (hm : Odd m)
    (hp : P^n = 1) (hq : (P⁻¹*Q)^m = 1) (h : Choice P Q R) : sign R = 1 := by
  have hs : Choice 1 (P⁻¹*Q) (P⁻¹*R) := by
    intro v
    rcases h v with he|he
    · left
      simp [he]
    right
    rw [mul_apply,mul_apply,he]
  have he := sign_of_power hm (selected_power hs hq)
  rwa [Perm.sign_mul,Perm.sign_inv,sign_of_power hn hp,one_mul] at he

omit [Fintype V] [DecidableEq V] in
private theorem middle {T : Perm (V × Fin 3)}
    (h : ∀ x, T x = tri P x ∨ T x = tri Q x ∨ x = tri P (T x) ∨ x = tri Q (T x))
    (v : V) : T (v,1) = (v,2) ∨ T (v,1) = (v,0) := by
  rcases h (v,1) with he|he|he|he
  · exact Or.inl he
  · exact Or.inl he
  · right
    have hh := congrArg (fun x => (tri P)⁻¹ x) he
    simpa only [inv_one,Perm.inv_apply_self] using hh.symm
  right
  have hh := congrArg (fun x => (tri Q)⁻¹ x) he
  simpa only [inv_one,Perm.inv_apply_self] using hh.symm

omit [Fintype V] [DecidableEq V] in
private theorem middle_hit {T : Perm (V × Fin 3)}
    (h : ∀ x, T x = tri P x ∨ T x = tri Q x ∨ x = tri P (T x) ∨ x = tri Q (T x))
    (hn : ∀ x, T (T x) ≠ x) (v : V) :
    T (v,0) = (v,1) ∨ T (v,1) = (v,0) := by
  rcases middle h v with he|he
  · left
    have hi : ∀ x, T⁻¹ x = tri P x ∨ T⁻¹ x = tri Q x ∨
        x = tri P (T⁻¹ x) ∨ x = tri Q (T⁻¹ x) := by
      intro x
      have hh := h (T⁻¹ x)
      rw [apply_inv_self] at hh
      tauto
    rcases middle hi v with hi'|hi'
    · have ht := hn (v,1)
      rw [he,← hi',apply_inv_self] at ht
      contradiction
    rw [← hi',apply_inv_self]
  exact Or.inr he

omit [Fintype V] [DecidableEq V] in
private theorem forward {T : Perm (V × Fin 3)}
    (h : ∀ x, T x = tri P x ∨ T x = tri Q x ∨ x = tri P (T x) ∨ x = tri Q (T x))
    (hn : ∀ x, T (T x) ≠ x) (x : V × Fin 3)
    (hx : T x = tri P x ∨ T x = tri Q x) :
    T (T x) = tri P (T x) ∨ T (T x) = tri Q (T x) := by
  by_cases ht : (T x).2 = 0
  · obtain ⟨v,hv⟩ : ∃ v, T x = (v,0) := ⟨_,Prod.ext rfl ht⟩
    rw [hv]
    left
    refine (middle_hit h hn v).resolve_right fun hh => ?_
    have hx' : x = (v,1) := T.injective (hv.trans hh.symm)
    subst x
    simp [hv] at hx
  have hu : (tri P)⁻¹ (T x) = (tri Q)⁻¹ (T x) := by
    generalize T x = z at ht ⊢
    rcases z with ⟨v,i⟩
    fin_cases i <;> first | rfl | exact (ht rfl).elim
  have back (y : V × Fin 3) (hy : T x = tri P y ∨ T x = tri Q y) :
      (tri P)⁻¹ (T x) = y := by
    rcases hy with hp|hq
    · rw [hp,Perm.inv_apply_self]
    rw [hu,hq,Perm.inv_apply_self]
  rcases h (T x) with he|he|he
  · exact Or.inl he
  · exact Or.inr he
  exact (hn x ((back _ he).symm.trans (back _ hx))).elim

omit [DecidableEq V] in
theorem directed_choice {T : Perm (V × Fin 3)}
    (h : ∀ x, T x = tri P x ∨ T x = tri Q x ∨ x = tri P (T x) ∨ x = tri Q (T x))
    (hc : 4 ≤ Fintype.card (V × Fin 3)) (ht : T.IsCycleOn Set.univ) :
    Choice (tri P) (tri Q) T ∨ Choice (tri P) (tri Q) T⁻¹ := by
  have ht' : T.IsCycleOn (↑(univ : Finset (V × Fin 3)) : Set _) := by simpa
  have hn (x) : T (T x) ≠ x := by
    intro he
    have hh : (T^2) x = x := by rw [pow_two,mul_apply,he]
    have hd := (ht'.pow_apply_eq (mem_univ x)).mp hh
    rw [card_univ] at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  by_cases hx : ∃ x, T x = tri P x ∨ T x = tri Q x
  · left
    obtain ⟨x,hx⟩ := hx
    have he (n : ℕ) :
        T ((T^n) x) = tri P ((T^n) x) ∨ T ((T^n) x) = tri Q ((T^n) x) := by
      induction n with
      | zero => exact hx
      | succ n ih =>
        rw [pow_succ',mul_apply]
        exact forward h hn _ ih
    intro y
    obtain ⟨n,_,rfl⟩ := ht'.exists_pow_eq (mem_univ x) (mem_univ y)
    exact he n
  right
  intro y
  have hh := h (T⁻¹ y)
  rw [Perm.apply_inv_self] at hh
  have hn' : ¬(y = tri P (T⁻¹ y) ∨ y = tri Q (T⁻¹ y)) := by
    intro he
    exact hx ⟨T⁻¹ y,by rwa [Perm.apply_inv_self]⟩
  tauto

/-- An even number of cities precludes a tour that uses only these transitions. -/
theorem no_cycle {T : Perm (V × Fin 3)} {n m : ℕ} (hn : Odd n) (hm : Odd m)
    (hp : P^n = 1) (hq : (P⁻¹*Q)^m = 1)
    (hc : 4 ≤ Fintype.card (V × Fin 3)) (he : Even (Fintype.card (V × Fin 3)))
    (ht : T.IsCycleOn Set.univ)
    (h : ∀ x, T x = tri P x ∨ T x = tri Q x ∨ x = tri P (T x) ∨ x = tri Q (T x)) :
    False := by
  have bad (S : Perm (V × Fin 3)) (hs : S.IsCycleOn Set.univ)
      (ha : Choice (tri P) (tri Q) S) : False := by
    have hb := choice_sign ((by decide : Odd 3).mul hn) hm (tri_power hp) (tri_relative hq) ha
    rw [FractionalCuts.sign_of_even_full_cycle hc he _ hs] at hb
    norm_num at hb
  rcases directed_choice h hc ht with hh|hh
  · exact bad T ht hh
  exact bad T⁻¹ ht.inv hh

#print axioms choice_sign
#print axioms no_cycle

end
end RailBridge.Lanes
