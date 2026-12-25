import SignExtension
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Prescribed binary comparisons in a graph of degeneracy two

Each edge asks for equal or different bits at its ends.
The choices on different edges may conflict. Each request has
probability two thirds under one finite rational law.
-/

namespace RailBridge.Signs

open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V}

private theorem sign_table (S : Finset V)
    (hd : ∀ A : Finset V, A.Nonempty → ∃ i ∈ A, (A.filter (G.Adj i)).card ≤ 2)
    (s : V → V → ℚ) (hs : ∀ u v, G.Adj u v → |s u v| = 1/3)
    (hsym : ∀ u v, G.Adj u v → s u v = s v u) :
    ∃ (J : Type) (_ : Fintype J) (p : J → ℚ) (x : V → J → ℚ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧ (∀ i ∈ S, ∀ j, |x i j| = 1) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        |productMean p (x u) (x v)| ≤ 1/3 ∧
        (G.Adj u v → productMean p (x u) (x v) = s u v) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨Unit,inferInstance,fun _ => 1,fun _ _ => 1,by simp [hS]⟩
    obtain ⟨i,hi,hc⟩ := hd S hS
    obtain ⟨J,inst,p,x,hp,ht,hx,hu⟩ := ih (S.erase i) (erase_ssubset hi)
    have hsub : S.filter (G.Adj i) ⊆ S.erase i := by
      intro v hv
      obtain ⟨hv,ha⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨ha.ne.symm,hv⟩
    obtain ⟨m,hm,hb,hreq⟩ := extend_mean ht hx (fun a ha b hb h => (hu a ha b hb h).1)
      (s i) hsub hc (fun v hv => hs i v (mem_filter.mp hv).2)
    let q (j : J × Bool) := p j.1 * (if j.2 then 1 + m j.1 else 1 - m j.1) / 2
    let y (v : V) (j : J × Bool) : ℚ :=
      if v = i then (if j.2 then 1 else -1) else x v j.1
    have hprev (u v : V) (h₁ : u ≠ i) (h₂ : v ≠ i) :
        productMean q (y u) (y v) = productMean p (x u) (x v) := by
      rw [productMean,productMean,Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      simp only [Fintype.sum_bool,q,y,if_true,Bool.false_eq_true,if_false,h₁,h₂]
      ring
    have hnew (v : V) (hv : v ≠ i) :
        productMean q (y i) (y v) = productMean p m (x v) := by
      rw [productMean,productMean,Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      simp only [Fintype.sum_bool,q,y,if_true,Bool.false_eq_true,if_false,hv]
      ring
    refine ⟨J × Bool,inferInstance,q,y,?_,?_,?_,?_⟩
    · rintro ⟨j,b⟩
      obtain ⟨hl,hr⟩ := abs_le.mp (hm j)
      apply div_nonneg (mul_nonneg (hp _) _) (by norm_num)
      cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> linarith
    · rw [Fintype.sum_prod_type,← ht]
      refine sum_congr rfl fun j _ => ?_
      simp only [Fintype.sum_bool,q,if_true,Bool.false_eq_true,if_false]
      ring
    · intro v hv j
      unfold y
      split
      · split <;> simp
      exact hx v (mem_erase.mpr ⟨by assumption,hv⟩) _
    intro u h₁ v h₂ hne
    by_cases hiu : u = i
    · subst u
      rw [hnew _ hne.symm]
      exact ⟨hb v (mem_erase.mpr ⟨hne.symm,h₂⟩),fun ha => hreq v (mem_filter.mpr ⟨h₂,ha⟩)⟩
    by_cases hiv : v = i
    · subst v
      rw [productMean_comm,hnew _ hiu]
      exact ⟨hb u (mem_erase.mpr ⟨hiu,h₁⟩),fun ha =>
        (hreq u (mem_filter.mpr ⟨h₁,ha.symm⟩)).trans (hsym i u ha.symm)⟩
    rw [hprev _ _ hiu hiv]
    exact hu _ (mem_erase.mpr ⟨hiu,h₁⟩) _ (mem_erase.mpr ⟨hiv,h₂⟩) hne

/-- A true edge label asks for unequal bits. A false label asks for equal bits.
Every nonempty induced subgraph must have a vertex of degree at most two. -/
theorem signed_comparisons [Fintype V]
    (hd : ∀ A : Finset V, A.Nonempty → ∃ i ∈ A, (A.filter (G.Adj i)).card ≤ 2)
    (t : V → V → Bool) (ht : ∀ u v, G.Adj u v → t u v = t v u) :
    ∃ (J : Type) (_ : Fintype J) (p : J → ℚ) (x : V → J → Bool),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
        ∀ u v, G.Adj u v →
          (∑ j, if (x u j ^^ x v j) = t u v then p j else 0) = 2/3 := by
  let s (u v : V) : ℚ := if t u v then -(1/3) else 1/3
  have hs (u v) (_ : G.Adj u v) : |s u v| = 1/3 := by
    unfold s
    split <;> norm_num
  obtain ⟨J,inst,p,x,hp,hsum,hx,hc⟩ :=
    sign_table univ hd s hs (fun u v ha => by simp [s,ht u v ha])
  let z u j := decide (x u j = -1)
  refine ⟨J,inst,p,z,hp,hsum,fun u v ha => ?_⟩
  have h := (hc u (mem_univ _) v (mem_univ _) ha.ne).2 ha
  have he (j) : (if (z u j ^^ z v j) = t u v then p j else 0) =
      (p j + (if t u v then (-1:ℚ) else 1) * (p j * (x u j * x v j))) / 2 := by
    rcases (abs_eq (by norm_num : (0:ℚ) ≤ 1)).mp (hx u (mem_univ _) j) with hu|hu <;>
      rcases (abs_eq (by norm_num : (0:ℚ) ≤ 1)).mp (hx v (mem_univ _) j) with hv|hv <;>
        cases ht' : t u v <;> norm_num [z,hu,hv]
  simp_rw [he,div_eq_mul_inv]
  rw [← sum_mul,sum_add_distrib,hsum,← mul_sum,← productMean,h]
  cases ht' : t u v <;> norm_num [s,ht']

#print axioms signed_comparisons

end
end RailBridge.Signs
