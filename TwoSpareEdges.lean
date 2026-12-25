import PartitionCharge
import RepairLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Two disjoint connections after prescribed deletions

Count crossing edges on partitions that respect the contracted set.
At minimum cut four, deletion of two arbitrary edges still permits two
disjoint connections.
-/

namespace RailBridge

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {K B : Finset E}

theorem two_after_partition (ha : Connected g univ)
    (h : ∀ f : V → V, (∀ e ∈ K, f (g e).1 = f (g e).2) →
      2 * ((univ.image f).card - 1) ≤
        ((univ.filter fun e => f (g e).1 ≠ f (g e).2) \ B).card) :
    ∃ X Y : Finset E, Disjoint X Y ∧ X ⊆ Kᶜ \ B ∧ Y ⊆ Kᶜ \ B ∧
      Connected g (K ∪ X) ∧ Connected g (K ∪ Y) := by
  let b (e : E) := if e ∉ B then 1 else 0
  obtain ⟨F,hF,hcap⟩ := (repair_counts_iff (g := fun _ : Fin 2 => g)
    (S := fun _ => K) (b := b) (fun _ => ha)).mp (by
      intro P l hl
      have hr (j : Fin 2) : 2 * ((univ.image (l j)).card - 1) ≤ (P \ B).card := by
        refine (h (l j) (fun e he => hl j e (.inl he))).trans (card_le_card ?_)
        intro e he
        obtain ⟨he,hb⟩ := mem_sdiff.mp he
        exact mem_sdiff.mpr
          ⟨by_contra fun h' => (mem_filter.mp he).2 (hl j e (.inr h')),hb⟩
      have he : (∑ e ∈ P, b e) = (P \ B).card := by
        simp only [b,← sum_filter,sum_const,smul_eq_mul,mul_one]
        congr 1
        ext e
        simp
      rw [he,Fin.sum_univ_two]
      have := hr 0
      have := hr 1
      omega)
  have bound (e : E) : (if e ∈ F 0 then 1 else 0) + (if e ∈ F 1 then 1 else 0) ≤ b e := by
    simpa only [copies,Fin.sum_univ_two] using hcap e
  have inside (i : Fin 2) : F i \ K ⊆ Kᶜ \ B := by
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨mem_compl.mpr h₂,fun hb => ?_⟩
    have hx := bound e
    simp [b,hb] at hx
    fin_cases i
    · exact hx.1 h₁
    exact hx.2 h₁
  have conn (i : Fin 2) : Connected g (K ∪ (F i \ K)) := by
    exact connected_mono (hF i) (by intro e; simp)
  refine ⟨_,_,?_,inside 0,inside 1,conn 0,conn 1⟩
  rw [disjoint_left]
  intro e h₁ h₂
  have hx := bound e
  by_cases hb : e ∈ B <;> simp [b,hb,(mem_sdiff.mp h₁).1,(mem_sdiff.mp h₂).1] at hx

theorem two_spare_edges (hB : B.card ≤ 2)
    (h4 : ∀ f : V → Bool, (∃ x y, f x ≠ f y) →
      (∀ e ∈ K, f (g e).1 = f (g e).2) →
      4 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card) :
    ∃ X Y : Finset E, Disjoint X Y ∧ X ⊆ Kᶜ \ B ∧ Y ⊆ Kᶜ \ B ∧
      Connected g (K ∪ X) ∧ Connected g (K ∪ Y) := by
  have ha : Connected g univ := by
    intro f hf u v
    by_contra h
    have := h4 f ⟨u,v,h⟩ (fun e _ => hf e (mem_univ _))
    simp [fun e => hf e (mem_univ _)] at this
  apply two_after_partition ha
  intro f hf
  by_cases h : (univ.image f).card ≤ 1
  · omega
  have hp := partition_edges g f 4 (fun _ => 0) (by
    intro j hj ho
    obtain ⟨x,_,hx⟩ := mem_image.mp hj
    obtain ⟨y,hy⟩ := ho
    simpa using h4 (fun v => decide (f v = j)) ⟨x,y,by simp [hx,hy]⟩
      (fun e he => by simp only [hf e he])) (by omega)
  simp only [sum_const_zero,add_zero] at hp
  have := card_le_card_sdiff_add_card (s := univ.filter fun e => f (g e).1 ≠ f (g e).2) (t := B)
  omega

#print axioms two_spare_edges

end RailBridge
