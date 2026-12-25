import CorePartition
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two global connections and a third in the exterior

Two connections can use a fixed core. The third must use only edges
of the exterior to extend a given set T. A spoke is available at most
once. An exterior edge is available at most twice.
-/

namespace RailBridge.Binary

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {H T K : Finset E} {S : Finset V} {r : V}

theorem core_connections
    (h3 : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
      3 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card)
    (hc : ∀ f : V → Bool, (∀ e ∈ K, f (g e).1 = f (g e).2) → ∀ v ∈ S, f v = f r)
    (ho : ∀ e ∉ H, (g e).1 ∈ S ∨ (g e).2 ∈ S)
    (hkt : K ⊆ T) (ht : Connected g (T ∪ H)) :
    ∃ X Y Z : Finset E, Connected g (K ∪ X) ∧ Connected g (K ∪ Y) ∧
      Connected g (T ∪ Z) ∧ Z ⊆ H ∧ X ∩ Y ⊆ H \ Z := by
  letI : Nonempty V := ⟨r⟩
  let t (e : E) := if e ∈ T ∪ H then g e else (r,r)
  let d (i : Fin 3) := if i = 2 then t else g
  let A (i : Fin 3) := if i = 2 then T else K
  let b (e) : ℕ := if e ∈ H then 2 else 1
  have ha (i) : Connected (d i) univ := by
    by_cases hi : i = 2
    · rw [show d i = t by simp [d,hi]]
      intro f hf
      apply ht f
      intro e he
      simpa only [t,if_pos he] using hf e (mem_univ _)
    simpa [d,hi] using connected_of_three_cut g h3
  obtain ⟨F,hF,hb⟩ := (repair_counts_iff (g := d) (S := A) (b := b) ha).mp (by
    intro P l hl
    have hroot (i : Fin 3) (v) (hv : v ∈ S) : l i v = l i r := by
      have hk (e) (he : e ∈ K) : l i (g e).1 = l i (g e).2 := by
        have ha' : e ∈ A i := by unfold A; split; exact hkt he; exact he
        have hd : d i e = g e := by
          have hu : e ∈ T ∪ H := mem_union_left _ (hkt he)
          unfold d
          split
          · exact if_pos hu
          rfl
        simpa only [hd] using hl i e (.inl ha')
      have hu := hc (fun x => decide (l i x = l i r))
        (fun e he => by simp only [hk e he]) v hv
      simpa using hu
    have hh (i : Fin 3) (hi : i ≠ 2) :
        2 * ((univ.image (l i)).card - 1) + ((univ.image (l 2)).card - 1) ≤
          ∑ e ∈ P, b e := by
      apply core_partition (r := r) h3 ht
      · intro e he
        simpa [d,hi] using hl i e (.inr he)
      · intro e he hp
        simpa only [d,if_pos rfl,t,if_pos he] using hl 2 e (.inr hp)
      intro e he
      rcases ho e he with h|h
      · exact .inl ⟨hroot i _ h,hroot 2 _ h⟩
      exact .inr ⟨hroot i _ h,hroot 2 _ h⟩
    rw [Fin.sum_univ_three]
    have := hh 0 (by decide)
    have := hh 1 (by decide)
    omega)
  refine ⟨F 0,F 1,F 2 ∩ H,?_,?_,?_,inter_subset_right,?_⟩
  · simpa [d,A] using hF 0
  · simpa [d,A] using hF 1
  · have h2 : Connected t (T ∪ F 2) := by simpa [d,A] using hF 2
    intro f hf
    apply h2 f
    intro e he
    by_cases hu : e ∈ T ∪ H
    · simp only [t,if_pos hu]
      apply hf
      simp only [mem_union,mem_inter] at he hu ⊢
      exact or_iff_not_imp_left.mpr fun h => ⟨he.resolve_left h,hu.resolve_left h⟩
    simp only [t,if_neg hu]
  intro e he
  obtain ⟨hx,hy⟩ := mem_inter.mp he
  have h := hb e
  simp only [copies,Fin.sum_univ_three,if_pos hx,if_pos hy,b] at h
  by_cases hh : e ∈ H
  · refine mem_sdiff.mpr ⟨hh,fun hz => ?_⟩
    simp [hh,(mem_inter.mp hz).1] at h
  rw [if_neg hh] at h
  omega

#print axioms core_connections

end RailBridge.Binary
