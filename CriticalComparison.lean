import CriticalMean
import CompareBalance

/-!
# Critical edges in the comparison distributions

The construction fixes the comparison frequency and the root masses.
Its bound at the specified vertex pays for one of the two possible
exceptions to the bound on monochrome probability.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

private theorem counted_mass {n : ℕ} (hn : 0 < n) (s : Fin 4) (t : Fin (3*n) → Fin 4)
    (h : let N (a : Fin 4) : ℕ := ∑ i, if t i = a then 1 else 0
         (s = 0 → N 1 = n ∧ N 2 = n ∧ N 3 = n) ∧ (s ≠ 0 → N 0 = n ∧ N s = 0)) :
    RootMass s (fun _ => (3 * (n:ℝ))⁻¹) t := by
  let N (a : Fin 4) : ℕ := ∑ i, if t i = a then 1 else 0
  have he : N s = 0 := by
    by_cases hs : s = 0
    · have ht : (∑ a, N a) = 3*n := by unfold N; rw [sum_comm]; simp
      obtain ⟨h₁,h₂,h₃⟩ := h.1 hs
      change N 1 = n at h₁
      change N 2 = n at h₂
      change N 3 = n at h₃
      rw [Fin.sum_univ_four] at ht
      rw [hs]
      omega
    exact (h.2 hs).2
  constructor
  · intro i hi
    have hi' := single_le_sum (s := univ) (f := fun j => if t j = s then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold N at he
    simp [hi,he] at hi'
  intro j hj
  have hj' : N j = n := by
    rcases hj with ⟨hs,hj⟩|⟨hs,rfl⟩
    · fin_cases j
      · contradiction
      · exact (h.1 hs).1
      · exact (h.1 hs).2.1
      · exact (h.1 hs).2.2
    exact (h.2 hs).1
  have heq : (N j : ℝ) * (3 * (n:ℝ))⁻¹ = 1/3 := by rw [hj']; field_simp; ring
  simpa only [N,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,ite_mul,
    one_mul,zero_mul] using heq

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {r : Fin 4 → E} {f : E} {t : Option V}
    {C : Option V → (E → Bool) → ℝ}

private theorem comparison_representatives (o : V) {J : Finset (Option V)}
    (hJ : J.card ≤ (if t = none then 0 else 2)) {m : V → ℝ}
    (hm : ∀ v, m v ≤ if some v = t then 0 else if some v ∈ J then 1/3 else 1/6)
    (Q : Finpartition (univ : Finset V)) :
    ∃ v : Finset V → V, (∀ B ∈ Q.parts, v B ∈ B) ∧
      6 * (∑ B ∈ Q.parts, m (v B)) ≤ Q.parts.card + (1:ℝ) := by
  let a := t.getD o
  let v (B : Finset V) := if a ∈ B then a else if h : B ∈ Q.parts then
    (Q.nonempty_of_mem_parts h).choose else o
  have hv (B) (hB : B ∈ Q.parts) : v B ∈ B := by
    by_cases h : a ∈ B
    · simp [v,h]
    simp only [v,h,hB,↓reduceIte]
    exact (Q.nonempty_of_mem_parts hB).choose_spec
  refine ⟨v,hv,?_⟩
  have hcnt : (Q.parts.filter fun B => some (v B) ∈ J).card ≤ J.card := by
    refine card_le_card_of_injOn (some ∘ v) (fun B hB => (mem_filter.mp hB).2) ?_
    intro B hB D hD heq
    have hb := (mem_filter.mp hB).1
    have hd := (mem_filter.mp hD).1
    exact (Q.part_eq_of_mem hb (hv B hb)).symm.trans
      (Q.part_eq_of_mem hd (Option.some.inj heq ▸ hv D hd))
  have h (B : Finset V) :
      6 * m (v B) + (if some (v B) = t then (1:ℝ) else 0) ≤
        1 + if some (v B) ∈ J then (1:ℝ) else 0 := by
    have h := hm (v B)
    split_ifs at h ⊢ <;> linarith
  have hh := sum_le_sum (s := Q.parts) fun B _ => h B
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_boole,sum_const,
    nsmul_eq_mul,mul_one] at hh
  by_cases ht : t = none
  · rw [if_pos ht] at hJ
    have hz := Nat.eq_zero_of_le_zero (hcnt.trans hJ)
    rw [hz,Nat.cast_zero] at hh
    linarith [Nat.cast_nonneg (α := ℝ) (Q.parts.filter fun B => some (v B) = t).card]
  rw [if_neg ht] at hJ
  have he : some (v (Q.part a)) = t := by
    rw [show v (Q.part a) = a from if_pos (Q.mem_part_self.mpr (mem_univ a))]
    cases t <;> simp_all only [a,Option.getD,not_true_eq_false]
  have h₁ : (1:ℝ) ≤ (Q.parts.filter fun B => some (v B) = t).card := by
    exact_mod_cast card_pos.mpr ⟨_,mem_filter.mpr ⟨Q.part_mem.mpr (mem_univ a),he⟩⟩
  have h₂ : ((Q.parts.filter fun B => some (v B) ∈ J).card : ℝ) ≤ 2 := by
    exact_mod_cast hcnt.trans hJ
  linarith only [hh,h₁,h₂]

/-- Every admissible comparison has a finite distribution with these
bounds, before any estimate of the repair cost. -/
theorem comparison_alternative (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card (Option V))
    (hr : Ports g r) (k s : Fin 4) (o : V)
    (hf : (t = none ∧ f ∉ star g none) ∨ (t ≠ none ∧ r k ≠ f ∧ f ∈ star g t))
    (hC : ∀ v, v ≠ t → StarPrice (star g v) (C v))
    (hc : t ≠ none → ∃ p : Fin 4 → E, Function.Injective p ∧ univ.image p = star g t ∧
      ∃ z : Fin 4 → ℝ, z 1 + z 2 + z 3 ≤ 0 ∧ ∀ x, C t x = z (cutState (x ∘ p)))
    (h0 : C none = fun _ => 0) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool), p ∈ stdSimplex ℝ I ∧
      (∀ i, Parity g (x i)) ∧ RootMass s p (fun i => cutState (x i ∘ r)) ∧
      sep p x (r k) f = 2/3 ∧ (∑ i, p i * ∑ v, C v (x i)) ≤ 0 ∧
      ∀ Q : Finpartition (univ : Finset V), ∃ v : Finset V → V, (∀ B ∈ Q.parts, v B ∈ B) ∧
        6 * (∑ B ∈ Q.parts, monoMass p x (star g (some (v B)))) ≤ Q.parts.card + (1:ℝ) := by
  have hp' : Ports g (r ∘ firstPort k) := by
    refine ⟨hr.1.comp (firstPort_injective _),?_⟩
    rw [← image_image,firstPort_image,hr.2]
  obtain ⟨J,hJ,A,ha,n,hpos,x,hx,hprice,⟨ha',ht,hm⟩,hd,hz,hs⟩ :=
    comparison_sample hg hl h6 hn hp' s (T := t) (b := 2) (f := f)
      (by rw [Function.comp_apply,firstPort_zero]
          exact hf.imp (fun h => ⟨rfl,h⟩) (fun h => ⟨.inl rfl,h⟩))
      (fun _ => rfl) hC hc h0
  let a := (3 * (n:ℝ))⁻¹
  let p (_ : Fin (3*n)) := a
  refine ⟨_,inferInstance,p,x,⟨fun _ => ha'.le,ht⟩,hx,?_,?_,?_,?_⟩
  · have heq : (fun i => cutState (x i ∘ r)) =
        fun i => cutState (x i ∘ (r ∘ firstPort k)) := by
      funext i
      exact (cutState_firstPort (x i ∘ r) (hr.even (hx i)) k).symm
    rw [heq]
    exact counted_mass hpos s _ ⟨hz,fun h => ⟨(hs h).1,(hs h).2.1⟩⟩
  · simp only [sep,rate,p,← mul_sum]
    have hd' : (∑ i, diff (x i (r k)) (x i f)) = 2 * (n:ℝ) := by
      have hd₁ := congrArg (Nat.cast : ℕ → ℝ) hd
      simp only [Function.comp_apply,firstPort_zero,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] at hd₁
      refine (sum_congr rfl fun i _ => ?_).trans hd₁
      by_cases hf : x i (r k) = x i f <;> simp [hf,diff]
    rw [hd']
    unfold a
    field_simp
    ring
  · simp only [p,← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos ha'.le hprice
  refine comparison_representatives o hJ (m := fun v => monoMass p x (star g (some v))) ?_
  intro v
  have heq (i) : (∃ b, ∀ e ∈ star g (some v), x i e = b) ↔
      ∀ e ∈ star g (some v), x i e = x i (A (some v)) := by
    exact ⟨fun ⟨_,h⟩ e he => (h e he).trans (h _ (ha _)).symm,fun h => ⟨_,h⟩⟩
  simpa only [monoMass,heq,↓reduceIte] using hm v

#print axioms comparison_alternative

end
end RailBridge.Paired
