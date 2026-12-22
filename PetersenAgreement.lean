import BipartiteDemand
import PetersenMarked
import ThreeMarks

/-!
# A common pair for two even colorings

The symmetric difference completes two colorings to three. If the
two colorings have no common agreement, each specified pair has
different colors in two rows. The Petersen parity obstruction excludes this.
-/

namespace Petersen
open Finset RailBridge RailBridge.Paired
noncomputable section

theorem common_pair {x y : Port → Bool}
    (hx : Parity (fun a => (a.1,(rotor a).1)) x)
    (hy : Parity (fun a => (a.1,(rotor a).1)) y) :
    ∃ v, x (v,false) = x (rotor.symm (v,false)) ∧
         y (v,false) = y (rotor.symm (v,false)) := by
  by_contra h
  let z : Fin 3 → Port → Bool := ![x,y,fun e => x e ^^ y e]
  have ht : ∀ e, z 2 e = (z 0 e ^^ z 1 e) := fun _ => rfl
  have he := parity_three (x := z) hx hy ht
  have hsep : ∀ v, 2/3 ≤ sep (fun _ => 1/3) z (v,false) (rotor.symm (v,false)) := by
    intro v
    rw [three_sep ht]
    split
    · next hv => exact (h ⟨v,hv⟩).elim
    exact le_rfl
  have hh := six_positive (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three]) he hsep
  norm_num at hh

/-- With at most five positive rows, one specified pair has
an agreement probability of two fifths or more. The probabilities can differ. -/
theorem frequent_pair {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {x : Ω → Port → Bool}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (he : ∀ i, Parity (fun a => (a.1,(rotor a).1)) (x i))
    (hc : (univ.filter fun i => 0 < p i).card ≤ 5) :
    ∃ v, 2/5 ≤ ∑ i, if x i (v,false) = x i (rotor.symm (v,false)) then p i else 0 := by
  classical
  let S := univ.filter fun i => 0 < p i
  have hsum : ∑ i ∈ S, p i = 1 := by
    refine Eq.trans (sum_subset (subset_univ S) ?_) hs
    intro i hi hn
    exact le_antisymm (not_lt.mp fun h => hn (mem_filter.mpr ⟨hi,h⟩)) (hp i)
  have hS : S.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro h
    simp [h] at hsum
  obtain ⟨a,ha,hmax⟩ := exists_max_image S p hS
  have hlarge : 1 ≤ 5*p a := calc
    _ = ∑ i ∈ S, p i := hsum.symm
    _ ≤ ∑ _i ∈ S, p a := sum_le_sum hmax
    _ = (S.card:ℝ) * p a := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hp a)
  let F (v : Edge) (i : Ω) := if x i (v,false) = x i (rotor.symm (v,false)) then p i else 0
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun v => ∑ i, F v i) univ_nonempty
  let M := ∑ i, F v i
  have hF (u i) : 0 ≤ F u i := by unfold F; split <;> simp [hp]
  have ham : p a ≤ M := by
    obtain ⟨u,hu,_⟩ := common_pair (he a) (he a)
    have hh := (single_le_sum (f := F u) (fun i _ => hF u i) (mem_univ a)).trans
      (hv u (mem_univ u))
    simpa only [F,if_pos hu] using hh
  have ht (i : Ω) (hi : i ∈ S.erase a) : p i ≤ M - p a := by
    obtain ⟨u,hu,hk⟩ := common_pair (he a) (he i)
    have hh := (sum_le_sum_of_subset_of_nonneg (f := F u)
      (subset_univ ({i,a} : Finset Ω)) (fun j _ _ => hF u j)).trans (hv u (mem_univ u))
    rw [sum_pair (mem_erase.mp hi).1] at hh
    exact le_sub_iff_add_le.mpr (by simpa only [F,if_pos hu,if_pos hk] using hh)
  have hrest : 1 - p a ≤ 4 * (M - p a) := calc
    _ = ∑ i ∈ S.erase a, p i := by rw [sum_erase_eq_sub ha,hsum]
    _ ≤ ∑ _i ∈ S.erase a, (M - p a) := sum_le_sum ht
    _ = ((S.erase a).card : ℝ) * (M - p a) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hcard : (S.erase a).card ≤ 4 := by
        rw [card_erase_of_mem ha]
        change S.card ≤ 5 at hc
        omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sub_nonneg.mpr ham)
  exact ⟨v,show (2:ℝ)/5 ≤ M by linarith⟩

#print axioms common_pair
#print axioms frequent_pair

/-- These simple bipartite quartic graphs have no specified pairs.
For at most five positive rows, the rank test requires at most seven steps.
The repair allowance on each edge must be `(n−2)/(5n)` or more. -/
theorem five_rows {n : ℕ} (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (Q : Equiv.Perm (W × Bool)),
      Fintype.card W = 120 * (n+1) ∧
      (∀ e, e.1 ≠ (Q e).1) ∧ Function.Injective (fun e => s(e.1,(Q e).1)) ∧
      (∃ z : W → Bool, ∀ e, z e.1 ≠ z (Q e).1) ∧
      (∀ f : W → Bool, PathSubtour.Nonconstant f →
        4 ≤ (univ.filter fun e => f e.1 ≠ f (Q e).1).card) ∧
      ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (x : Ω → W × Bool → Bool),
        (∀ w, 0 ≤ p w) → (∑ w, p w = 1) →
        (∀ w, Parity (fun e => (e.1,(Q e).1)) (x w)) →
        (univ.filter fun w => 0 < p w).card ≤ 5 →
        (ColorRank (fun e => (e.1,(Q e).1)) p x → n ≤ 7) ∧
        (∀ b : ℝ, PartitionBounds (fun _ e => (e.1,(Q e).1))
          (fun a : Ω × Bool => color (x a.1) a.2) (fun a => p a.1) (fun _ => b) →
          (n:ℝ) - 2 ≤ 5*n*b) := by
  obtain ⟨W,hW,dW,Q,j,hc,hQ,hi,hb,hcut,_,h⟩ := Subdivision.force_pairs hn rotor_ne rotor_four
  refine ⟨W,hW,dW,Q,?_,hQ,hi,hb,hcut,?_⟩
  · rw [hc,Fintype.card_fin]
    ring
  intro Ω _ p x hp hs hx hm
  obtain ⟨he,hr,ht⟩ := h p x hp hx
  obtain ⟨v,hv⟩ := frequent_pair hp hs he hm
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlow := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hn')
  constructor
  · intro hR
    have hle := hlow.trans ((hr hR).2 v)
    exact_mod_cast (show (n:ℝ) ≤ 7 by linarith)
  intro b ht'
  have hle := hlow.trans ((ht b ht').2 v)
  linarith

#print axioms five_rows

end
end Petersen
