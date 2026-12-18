import EvenPartitions
import SplitUncross

/-!
# Dominance by compatible partitions

Two copies of a split give a subtour inequality.
A change of the handle keeps the parity of each price.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

omit [Fintype V] in
private theorem twice_price (A : Finset V) (M : Multiset (Finset V)) (H : V → ℕ) :
    rounded (halfDist (A ::ₘ A ::ₘ M)) H =
      fun u v => rounded (halfDist M) (fun z => H z + if z ∈ A then 1 else 0) u v +
        delta A u v := by
  funext a b
  rw [← cast_across]
  simp only [rounded,halfDist,lengthSum_cons]
  norm_cast
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [across,ha,hb] <;> omega

theorem split_dominance (hx : SubtourFeasible x) (r : V)
    (hp : ∀ (s : Finset (Finpartition (univ : Finset V))) (H : V → ℕ),
      (∀ P ∈ s, 3 ≤ P.parts.card) → (∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → Compatible P Q) →
        Odd (cells s) → (cells s : ℝ) + 1 ≤ objective (rounded (changes s) H) x)
    (L : Multiset (Finset V)) (H : V → ℕ)
    (hl : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ) (he : ∀ a b, Even (lengthSum L a b))
    (ho : Odd L.card) :
    (L.card : ℝ) + 1 ≤ objective (rounded (halfDist L) H) x := by
  obtain ⟨M,hm,hM,heq⟩ := orient_splits r L hl
  obtain ⟨K,hk,hn,hc,hroot,hp',hle⟩ := uncross r M hM
  clear hroot
  have he' (a b : V) : Even (lengthSum K a b) := by
    rw [Nat.even_iff,hp',heq]
    exact Nat.even_iff.mp (he a b)
  have hmono (u v : V) : rounded (halfDist K) H u v ≤ rounded (halfDist L) H u v := by
    apply rounded_mono
    unfold halfDist
    rw [← heq]
    exact Nat.div_le_div_right (hle u v)
  have hdom : objective (rounded (halfDist K) H) x ≤ objective (rounded (halfDist L) H) x :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (hmono u v) (hx.nonneg u v)) (by norm_num)
  refine le_trans ?_ hdom
  rw [← hm,← hk] at ho ⊢
  clear hdom hmono hle hk hp'
  induction ht : K.card using Nat.strong_induction_on generalizing K H with
  | h n ih =>
    by_cases hd : K.Nodup
    · let F : Finset (Finset V) := ⟨K,hd⟩
      obtain ⟨s,h1,h2,h3,h4⟩ := partition_system F r hn hc he'
      have hn' : cells s = n := h3.trans ht
      have hv : halfDist K = changes s := by
        funext a b
        change span F a b / 2 = _
        rw [h4]
        omega
      rw [hv,← hn']
      exact hp s H h1 h2 (h3.symm ▸ ho)
    rw [Multiset.nodup_iff_count_le_one] at hd
    push_neg at hd
    obtain ⟨A,hA⟩ := hd
    obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp (Nat.lt_trans
      (by decide : 0 < 1) hA))
    rw [Multiset.count_cons_self] at hA
    obtain ⟨E,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp
      (show 0 < D.count A by omega))
    have hne := hn A (by simp)
    have hcut := hx.subtour A hne.1 (fun h => hne.2 (h.symm ▸ mem_univ _))
    rw [twice_price,objective_add,objective_delta hx.symm]
    simp only [Multiset.card_cons,Nat.odd_iff] at ho ht
    have hz := ih E.card (by omega) (fun z => H z + if z ∈ A then 1 else 0) E
      (by rw [Nat.odd_iff]; omega)
      (fun S hS => hn S (by simp [hS]))
      (fun A hA B hB => hc A (by simp [hA]) B (by simp [hB]))
      (by
        intro a b
        have hw := he' a b
        simp only [Nat.even_iff,lengthSum_cons] at hw ⊢
        omega) rfl
    rw [← ht]
    push_cast
    linarith

#print axioms split_dominance
end
end HalfCuts
