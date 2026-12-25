import FactorSelection
import ConnectedParityCut

/-!
# Three connected even subsets from a Hamiltonian cycle

Use the cycle, a second connected even subset and their symmetric
difference. Each edge occurs twice or does not occur. Each pair with
one edge on the Hamiltonian cycle has odd incidence in exactly two rows.
-/

namespace RailBridge.FactorTree

open Finset Uniform CutParityLaw

variable {V E W : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A : Finset E}

private theorem cut_row {X : Finset E} (hx : EvenState g X) (hc : Connected g X)
    (z : V → Bool) (hz : PathSubtour.Nonconstant z) :
    let n := crossing g (fun e => if e ∈ X then 1 else 0) z
    2 ≤ n ∧ Even n := by
  let U := univ.filter fun v => z v = true
  have h : crossing g (fun e => if e ∈ X then 1 else 0) z = (X ∩ border g U).card := by
    unfold crossing
    rw [show X ∩ border g U = univ.filter (fun e => e ∈ X ∧ z (g e).1 ≠ z (g e).2) by
      ext e
      simp [U], card_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : z (g e).1 = z (g e).2 <;> simp [h]
  have hp : 0 < crossing g (fun e => if e ∈ X then 1 else 0) z := by
    obtain ⟨x,y,hxy⟩ := hz
    have hex : ∃ e ∈ X, z (g e).1 ≠ z (g e).2 := by
      apply Classical.byContradiction
      intro he
      push_neg at he
      exact hxy (hc z he x y)
    obtain ⟨e,he,hne⟩ := hex
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨e,mem_univ _,by simp [hne,he]⟩
  have hpar := even_inter_border hx U
  dsimp only
  rw [h] at hp ⊢
  exact ⟨by obtain ⟨m,hm⟩ := hpar; omega,hpar⟩

theorem three_rows {Y : Finset E} (ha : EvenState g A) (hc : Connected g A)
    (he : EvenState g Y) (hy : Connected g Y) (hs : Connected g (symmDiff A Y)) :
    ∃ f : Fin 3 → E → ℕ, (∀ j e, f j e ≤ 1) ∧
      (∀ e, (∑ j, f j e) ≤ 2 ∧ Even (∑ j, f j e)) ∧
      (∀ j z, PathSubtour.Nonconstant z →
        2 ≤ crossing g (f j) z ∧ Even (crossing g (f j) z)) ∧
      ∀ e q, (e ∈ A ↔ q ∉ A) → (univ.filter fun j => Odd (f j e + f j q)).card = 2 := by
  let S : Fin 3 → Finset E := ![A,Y,symmDiff A Y]
  let f (j) (e) := if e ∈ S j then 1 else 0
  have ht : EvenState g (symmDiff A Y) := by
    intro u
    rw [sum_symmDiff,ha u,he u,add_zero]
  have hv (j) : EvenState g (S j) ∧ Connected g (S j) := by
    fin_cases j
    · exact ⟨ha,hc⟩
    · exact ⟨he,hy⟩
    exact ⟨ht,hs⟩
  have hsum (e) : (∑ j, f j e) ≤ 2 ∧ Even (∑ j, f j e) := by
    rw [Fin.sum_univ_three]
    by_cases h : e ∈ A <;> by_cases k : e ∈ Y <;>
      simp [f,S,mem_symmDiff,h,k]
  refine ⟨f,fun j e => ?_,hsum,fun j => cut_row (hv j).1 (hv j).2,fun e q h => ?_⟩
  · unfold f
    split <;> decide
  have hf : f 0 e + f 0 q = 1 := by
    by_cases k : q ∈ A <;> simp [f,S,h,k]
  have hpar := Even.add (hsum e).2 (hsum q).2
  rw [card_filter,Fin.sum_univ_three]
  simp only [Nat.odd_iff]
  rw [Fin.sum_univ_three,Fin.sum_univ_three,Nat.even_iff] at hpar
  split_ifs <;> omega

/-- The component labels of the second factor form a rooted tree after
parallel edges and loops in the quotient are ignored. -/
theorem tree_rows [Fintype W] (hc : Connected g A)
    (hdeg : ∀ q : V → ℕ, (∑ e ∈ A, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v)
    (h4 : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      4 ≤ (univ.filter fun e => z (g e).1 ≠ z (g e).2).card)
    (he : EvenState g Aᶜ) {c : V → W} (hs : Function.Surjective c)
    (hb : ∀ e ∈ Aᶜ, c (g e).1 = c (g e).2)
    (hj : ∀ f : V → Bool, (∀ e ∈ Aᶜ, f (g e).1 = f (g e).2) →
      ∀ u v, c u = c v → f u = f v)
    {p : W → W} {d : W → ℕ} {r : W} (hr : p r = r)
    (hd : ∀ i, i ≠ r → d (p i) < d i)
    (ht : ∀ e ∈ A, c (g e).1 = c (g e).2 ∨
      p (c (g e).1) = c (g e).2 ∨ p (c (g e).2) = c (g e).1) :
    ∃ f : Fin 3 → E → ℕ, (∀ j e, f j e ≤ 1) ∧
      (∀ e, (∑ j, f j e) ≤ 2 ∧ Even (∑ j, f j e)) ∧
      (∀ j z, PathSubtour.Nonconstant z →
        2 ≤ crossing g (f j) z ∧ Even (crossing g (f j) z)) ∧
      ∀ e q, (e ∈ A ↔ q ∉ A) → (univ.filter fun j => Odd (f j e + f j q)).card = 2 := by
  have hb4 (U : Finset V) (hn : U.Nonempty) (hu : U ≠ univ) : 4 ≤ (border g U).card := by
    obtain ⟨x,hx⟩ := hn
    have hne : ∃ y, y ∉ U := by
      by_contra! h
      exact hu (eq_univ_of_forall h)
    obtain ⟨y,hy⟩ := hne
    simpa [border] using h4 (fun v => decide (v ∈ U)) ⟨x,y,by simp [hx,hy]⟩
  obtain ⟨Y,hy,hc',hs'⟩ := two_parts hc hdeg hb4 he hs hb hj hr hd ht
  exact three_rows (evenState_of_deg_two hdeg) hc hy hc' hs'

#print axioms tree_rows

end RailBridge.FactorTree
