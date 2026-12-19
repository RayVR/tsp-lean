import CycleSpread
import CycleAlternation
import RotationCuts
import FactorBits

/-!
# Cut size after the selection of cycle edges

A rail has one color at both ends. Each selected side preserves that color.
Each site with both colors contributes two or more edges to the cut.
-/

namespace CyclePorts

open Finset RailBridge

variable {V E : Type} {k : ℕ} [NeZero k]

theorem both_colors (f : E → Bool) (hf : ∃ i j, f i ≠ f j) (b : Bool) : ∃ e, f e = b := by
  obtain ⟨u,v,huv⟩ := hf
  by_cases h : f u = b
  · exact ⟨u,h⟩
  have hbool : ∀ a c d : Bool, a ≠ c → a ≠ d → c = d := by decide
  exact ⟨v,hbool _ _ _ huv h⟩

/-- A nonconstant sequence on a circle changes value twice or more. -/
private theorem circle_changes (f : Fin k → Bool) (h : ∃ i j, f i ≠ f j) :
    2 ≤ ∑ i, if f i ≠ f (i+1) then 1 else (0 : ℕ) := by
  have hex : ∃ i, f i ≠ f (i+1) := by
    by_contra! he
    have hc (i : Fin k) : f i = f 0 := by
      induction hi : i.val using Nat.strong_induction_on generalizing i with
      | h n ih =>
        by_cases hz : i = 0
        · rw [hz]
        have hl : (i - 1).val < n := by
          rw [Fin.val_sub_one_of_ne_zero hz]
          have hv : i.val ≠ 0 := by simpa only [Fin.val_zero] using Fin.val_ne_of_ne hz
          omega
        exact (by simpa only [sub_add_cancel] using (he (i-1)).symm :
          f i = f (i-1)).trans (ih _ hl _ rfl)
    obtain ⟨i,j,hij⟩ := h
    exact hij ((hc i).trans (hc j).symm)
  obtain ⟨i,hi⟩ := hex
  obtain ⟨j,hij,hj⟩ := permutation_changes (Equiv.addRight (1 : Fin k)) f (p := i) hi
  rw [← card_filter]
  exact one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,j,mem_filter.mpr ⟨mem_univ _,hj⟩,hij⟩

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (p : (E × Bool) ≃ (V × Fin k))
    (C : Equiv.Perm (E × Bool))
    (hC : ∀ j, p (C j) = ((p j).1,(p j).2 + 1))

include hC

omit [DecidableEq E] [DecidableEq V] in
theorem circle_count {d : ℕ} (f : E → Bool) (g : V × Fin k → Bool)
    (hg : ∀ j, g (p j) = f j.1)
    (hx : d ≤ (univ.filter fun v => ∃ i j, g (v,i) ≠ g (v,j)).card) :
    2 * d ≤ (univ.filter fun j : E × Bool => f j.1 ≠ f (C j).1).card := by
  let a (x : V × Fin k) := if g x ≠ g (x.1,x.2 + 1) then 1 else (0 : ℕ)
  have he : (univ.filter fun j : E × Bool => f j.1 ≠ f (C j).1).card = ∑ x, a x := by
    rw [card_filter, ← Equiv.sum_comp p a]
    apply sum_congr rfl
    intro j _
    unfold a
    rw [← hC, hg,hg]
  rw [he,Fintype.sum_prod_type]
  refine le_trans (Nat.mul_le_mul_left 2 hx) ?_
  rw [card_filter,mul_sum]
  refine sum_le_sum fun v _ => ?_
  split_ifs with h
  · simpa only [mul_one] using circle_changes (fun i => g (v,i)) h
  simp

/-- A cut that respects the selected sides has twelve or more edges. -/
theorem cycle_boundary (hk : 4 ≤ k)
    (hi : ∀ v, Function.Injective (neighbor p v))
    (hn : ∀ v, v ∉ neighbors p v)
    (hgirth : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 →
      ∃ v ∈ T, (T ∩ neighbors p v).card ≤ 1)
    (hsep : ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (neighbors p v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card)
    (M : Finset E)
    (hm : ∀ v, (univ.filter (fun i : Fin k => (p.symm (v,i)).1 ∈ M)).card = k % 2)
    (s : V × Fin k → Bool)
    (hs : ∀ v i, (p.symm (v,i)).1 ∉ M → s (v,i) ≠ s (v,i-1))
    (hd : ∀ v i, (p.symm (v,i)).1 ∈ M → s (v,i) = s (v,i-1))
    (ho : ∀ e ∈ M, s (p (e,false)) ≠ s (p (e,true)))
    (f : E → Bool) (hf : ∃ i j, f i ≠ f j)
    (hc : ∀ j, s (p j) = true → f j.1 = f (C j).1) :
    12 ≤ (univ.filter fun j : E × Bool => f j.1 ≠ f (C j).1).card := by
  let g (x : V × Fin k) := f (p.symm x).1
  have hg (j) : g (p j) = f j.1 := by simp [g]
  have hr (e) : g (p (e,false)) = g (p (e,true)) := by rw [hg,hg]
  have he (v i) (h : s (v,i) = true) : g (v,i) = g (v,i+1) := by
    have hj := hc (p.symm (v,i)) (by simpa using h)
    rw [← hg,← hg,hC] at hj
    simpa only [Equiv.apply_symm_apply] using hj
  apply circle_count p C hC (d := 6) f g hg
  apply six_sites p hk hi hn hgirth hsep M hm g hr
  · intro b
    apply exists_nonmatched_port hk p M hm s g ho hr he b
    obtain ⟨e,rfl⟩ := both_colors f hf b
    exact ⟨(p (e,false)).1,(p (e,false)).2,hg (e,false)⟩
  intro b
  exact two_nonmatched_ports hk p M hm s g hs hd he b

#print axioms cycle_boundary

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem port_parity (M : Finset E) (s : V × Fin k → Bool)
    (P : Finset (E × Bool)) (hp : ∀ j, j ∈ P ↔ s (p j) = true)
    (hs : ∀ v i, (p.symm (v,i)).1 ∉ M → s (v,i) ≠ s (v,i-1))
    (hd : ∀ v i, (p.symm (v,i)).1 ∈ M → s (v,i) = s (v,i-1))
    (j : E × Bool) : (portDegree C P j : ZMod 2) = if j.1 ∈ M then 0 else 1 := by
  have hprev : p (C.symm j) = ((p j).1,(p j).2 - 1) := by
    have h := hC (C.symm j)
    rw [Equiv.apply_symm_apply] at h
    exact Prod.ext (congrArg Prod.fst h).symm
      (eq_sub_iff_add_eq.mpr (congrArg Prod.snd h).symm)
  have h1 := hs (p j).1 (p j).2
  have h2 := hd (p j).1 (p j).2
  simp only [Prod.mk.eta,Equiv.symm_apply_apply] at h1 h2
  simp only [portDegree,hp,hprev]
  by_cases h : j.1 ∈ M
  · specialize h2 h
    rw [if_pos h,h2]
    cases s ((p j).1,(p j).2 - 1) <;> decide
  specialize h1 h
  rw [if_neg h]
  revert h1
  cases s (p j) <;> cases s ((p j).1,(p j).2 - 1) <;> decide

theorem cycle_pair (hk : 4 ≤ k)
    (hi : ∀ v, Function.Injective (neighbor p v))
    (hn : ∀ v, v ∉ neighbors p v)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 →
      ∃ v ∈ T, (T ∩ neighbors p v).card ≤ 1)
    (hsep : ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (neighbors p v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card)
    (M : Finset E)
    (hm : ∀ v, (univ.filter (fun i : Fin k => (p.symm (v,i)).1 ∈ M)).card = k % 2) :
    ∃ S : Finset (E × Bool), ∀ P ∈ ({S,Sᶜ} : Finset (Finset (E × Bool))),
      (∀ j, (portDegree C P j : ZMod 2) = if j.1 ∈ M then 0 else 1) ∧
      ∀ g : E → Bool, (∃ i j, g i ≠ g j) → (∀ j ∈ P, g j.1 = g (C j).1) →
        12 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card := by
  obtain ⟨s,hd,hs⟩ := cycle_alternation hk p M hm
  have he (v i) (h : (p.symm (v,i)).1 ∈ M) : s (v,i) = s (v,i-1) :=
    (hd v i h).1.trans (hd v i h).2.symm
  have ho (e) (h : e ∈ M) : s (p (e,false)) ≠ s (p (e,true)) := by
    have ha (b : Bool) : s (p (e,b)) = b := by
      have hp : (p.symm (p (e,b))).1 ∈ M := by simpa using h
      simpa using (hd (p (e,b)).1 (p (e,b)).2 hp).1
    rw [ha,ha]
    decide
  let S := univ.filter fun j => s (p j)
  refine ⟨S,?_⟩
  intro P hP
  obtain ⟨t,ht,hts,hte,hto⟩ : ∃ t : V × Fin k → Bool, (∀ j, j ∈ P ↔ t (p j) = true) ∧
      (∀ v i, (p.symm (v,i)).1 ∉ M → t (v,i) ≠ t (v,i-1)) ∧
      (∀ v i, (p.symm (v,i)).1 ∈ M → t (v,i) = t (v,i-1)) ∧
      (∀ e ∈ M, t (p (e,false)) ≠ t (p (e,true))) := by
    simp only [mem_insert,mem_singleton] at hP
    rcases hP with rfl|rfl
    · exact ⟨s,by simp [S],hs,he,ho⟩
    refine ⟨fun j => !(s j),by simp [S],?_,?_,?_⟩
    · intro v i h
      simpa using hs v i h
    · intro v i h
      exact congrArg Bool.not (he v i h)
    intro e h
    simpa using ho e h
  refine ⟨port_parity p C hC M t P ht hts hte,?_⟩
  intro g hne h
  exact cycle_boundary p C hC hk hi hn hg hsep M hm t hts hte hto g hne
    (fun j hj => h j ((ht j).mpr hj))

#print axioms cycle_pair

end CyclePorts
