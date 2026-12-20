import OddCutPoint

/-!
# Low-weight matchings on cycle ports

For odd `k`, a `(k − 1)`-edge-connected `k`-regular multigraph has a finite list of
perfect matchings. Each edge occurs in `1 / k` of these matchings. Thus, one
matching has weight at most `1 / k` of the total weight. For even `k`, the
empty set gives the degree and weight bounds.
-/

namespace CyclePorts

open Finset RailBridge

theorem port_regular {V E : Type} {k : ℕ} [Fintype V] [Fintype E]
    (p : (E × Bool) ≃ (V × Fin k)) (F : V → ℕ) :
    (∑ e, (F (p (e, false)).1 + F (p (e, true)).1)) = k * ∑ v, F v := by
  have h := Equiv.sum_comp p (fun q : V × Fin k => F q.1)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, ← mul_sum] at h
  simpa [add_comm] using h

theorem port_injective {V E : Type} {k : ℕ} (p : (E × Bool) ≃ (V × Fin k))
    (hloop : ∀ e, (p (e,false)).1 ≠ (p (e,true)).1)
    (v : V) : Function.Injective (fun i => (p.symm (v,i)).1) := by
  intro i₁ i₂ h
  rcases h₁ : p.symm (v, i₁) with ⟨e₁, b₁⟩
  rcases h₂ : p.symm (v, i₂) with ⟨e₂, b₂⟩
  have he : e₁ = e₂ := by simpa [h₁, h₂] using h
  subst he
  have hp₁ : p (e₁, b₁) = (v, i₁) := by rw [← h₁, Equiv.apply_symm_apply]
  have hp₂ : p (e₁, b₂) = (v, i₂) := by rw [← h₂, Equiv.apply_symm_apply]
  cases b₁ <;> cases b₂
  · exact congrArg Prod.snd (hp₁.symm.trans hp₂)
  · exact (hloop e₁ (by rw [congrArg Prod.fst hp₁, congrArg Prod.fst hp₂])).elim
  · exact (hloop e₁ (by rw [congrArg Prod.fst hp₂, congrArg Prod.fst hp₁])).elim
  · exact congrArg Prod.snd (hp₁.symm.trans hp₂)

theorem port_match {V E : Type} {k : ℕ} (p : (E × Bool) ≃ (V × Fin k))
    (hloop : ∀ e, (p (e,false)).1 ≠ (p (e,true)).1) (F : Finset E) (v : V)
    (hcov : ∃! e, e ∈ F ∧ ((p (e,false)).1 = v ∨ (p (e,true)).1 = v)) :
    ∃! i : Fin k, (p.symm (v,i)).1 ∈ F := by
  let d : E → V × V := fun e => ((p (e,false)).1,(p (e,true)).1)
  obtain ⟨e, ⟨heF, hev⟩, huniq⟩ := hcov
  have hex : ∃ i : Fin k, (p.symm (v, i)).1 = e := by
    rcases hev with h1 | h2
    · refine ⟨(p (e, false)).2, ?_⟩
      have hpair : (v, (p (e, false)).2) = p (e, false) := Prod.ext h1.symm rfl
      rw [hpair, Equiv.symm_apply_apply]
    · refine ⟨(p (e, true)).2, ?_⟩
      have hpair : (v, (p (e, true)).2) = p (e, true) := Prod.ext h2.symm rfl
      rw [hpair, Equiv.symm_apply_apply]
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, by dsimp; rwa [hi], fun i' hi' => ?_⟩
  have hinc : (d (p.symm (v, i')).1).1 = v ∨ (d (p.symm (v, i')).1).2 = v := by
    rcases hpk : p.symm (v, i') with ⟨e', s⟩
    have hport : p (e', s) = (v, i') := by rw [← hpk, Equiv.apply_symm_apply]
    cases s
    · left
      simpa [d] using congrArg Prod.fst hport
    · right
      simpa [d] using congrArg Prod.fst hport
  have heq : (p.symm (v, i')).1 = e := huniq (p.symm (v, i')).1 ⟨hi', hinc⟩
  exact port_injective p hloop v (heq.trans hi.symm)

theorem odd_matching_law {V E : Type} {k : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (hk : Odd k) (p : (E × Bool) ≃ (V × Fin k))
    (hloop : ∀ e, (p (e, false)).1 ≠ (p (e, true)).1)
    (hcut : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      k - 1 ≤ boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) f) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (F : J → Finset E),
      (∀ j v, ∃! i : Fin k, (p.symm (v, i)).1 ∈ F j) ∧
      ∀ e, k * (univ.filter fun j => e ∈ F j).card = Fintype.card J := by
  let d : E → V × V := fun e => ((p (e, false)).1, (p (e, true)).1)
  have hreg : ∀ F : V → ℕ, (∑ e, (F (d e).1 + F (d e).2)) = k * ∑ v, F v :=
    port_regular p
  have heven : Even (Fintype.card V) := by
    have hcard := hreg (fun _ => 1)
    simp only [sum_const, card_univ, smul_eq_mul, mul_one] at hcard
    have hmul : Even (k * Fintype.card V) := ⟨Fintype.card E, by omega⟩
    exact (Nat.even_mul.mp hmul).resolve_left (Nat.not_even_iff_odd.mpr hk)
  have hpt : OddMatching.Point (graphPoint k d) :=
    odd_cut_point d hk.pos hloop hreg (odd_width d hk heven hreg hcut)
  obtain ⟨J, _, _, F, hcov, hfreq⟩ := hpt.label_cover d hk.pos hloop hreg
  exact ⟨J, inferInstance, inferInstance, F, fun j v => port_match p hloop (F j) v (hcov j v), hfreq⟩

theorem cheap_of_uniform {E J : Type} {k : ℕ} [Fintype E] [DecidableEq E]
    [Fintype J] [Nonempty J]
    (F : J → Finset E)
    (hf : ∀ e, k * (univ.filter fun j => e ∈ F j).card = Fintype.card J)
    (w : E → ℝ) :
    ∃ j, (k : ℝ) * ∑ e ∈ F j, w e ≤ ∑ e, w e := by
  have hsum : (∑ j : J, (k : ℝ) * ∑ e ∈ F j, w e) = ∑ _j : J, ∑ e : E, w e := by
    calc
      (∑ j : J, (k : ℝ) * ∑ e ∈ F j, w e)
          = ∑ j : J, ∑ e : E, if e ∈ F j then (k : ℝ) * w e else 0 := by
            refine sum_congr rfl fun j _ => ?_
            rw [mul_sum, sum_ite_mem, univ_inter]
      _ = ∑ e : E, ∑ j : J, if e ∈ F j then (k : ℝ) * w e else 0 := sum_comm
      _ = ∑ e : E, (Fintype.card J : ℝ) * w e := by
            refine sum_congr rfl fun e _ => ?_
            have hfe : (k : ℝ) * ((univ.filter fun j => e ∈ F j).card : ℝ) =
                (Fintype.card J : ℝ) := by exact_mod_cast hf e
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            linear_combination w e * hfe
      _ = ∑ _j : J, ∑ e : E, w e := by
            rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  by_contra h
  push_neg at h
  have hlt : (∑ _j : J, ∑ e : E, w e) < ∑ j : J, (k : ℝ) * ∑ e ∈ F j, w e :=
    sum_lt_sum_of_nonempty univ_nonempty fun j _ => h j
  exact lt_irrefl _ (hsum ▸ hlt)

theorem cheap_cycle_matching {V E : Type} {k : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (p : (E × Bool) ≃ (V × Fin k))
    (hloop : ∀ e, (p (e, false)).1 ≠ (p (e, true)).1)
    (hcut : Odd k → ∀ f : V → Bool, PathSubtour.Nonconstant f →
      k ≤ boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) f)
    (w : E → ℝ) :
    ∃ M : Finset E,
      (∀ v, (univ.filter (fun i : Fin k => (p.symm (v, i)).1 ∈ M)).card = k % 2) ∧
      (k : ℝ) * (∑ e ∈ M, w e) ≤ ((k % 2 : ℕ) : ℝ) * ∑ e, w e := by
  rcases Nat.even_or_odd k with heven | hodd
  · refine ⟨∅, ?_, ?_⟩
    · intro v
      simp [Nat.even_iff.mp heven]
    · simp [Nat.even_iff.mp heven]
  · obtain ⟨J, _, _, F, hcov, hfreq⟩ := odd_matching_law hodd p hloop
      (fun f hf => (Nat.sub_le k 1).trans (hcut hodd f hf))
    obtain ⟨j, hj⟩ := cheap_of_uniform F hfreq w
    refine ⟨F j, ?_, by simpa only [Nat.odd_iff.mp hodd,Nat.cast_one,one_mul] using hj⟩
    intro v
    obtain ⟨i₀, hi₀, huniq⟩ := hcov j v
    have hfilt : univ.filter (fun i : Fin k => (p.symm (v, i)).1 ∈ F j) = {i₀} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hi => huniq i hi, fun hi => hi ▸ hi₀⟩
    rw [hfilt, card_singleton, Nat.odd_iff.mp hodd]

#print axioms port_regular
#print axioms odd_matching_law
#print axioms cheap_of_uniform
#print axioms cheap_cycle_matching

end CyclePorts
