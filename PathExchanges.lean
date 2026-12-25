import CapRowJoin

/-!
# Exchanges on four successive positions

The two outer edges of a three-step path can change places. Its middle edge
stays fixed. Disjoint triples of steps give independent choices.
-/

namespace RailBridge.Subdivision.Triangles

open Finset CircuitSwitch

noncomputable section

variable {I : Type} {n : ℕ} {R : Equiv.Perm (I × Bool)}

/-- The first of the two choices uses skips. The other uses steps. -/
def four (R : Equiv.Perm (I × Bool)) (n : ℕ) (i : I) (t : ℕ) (free : Bool) :
    Fin 4 → City I (n+2) :=
  let a := word R n i
  ![a (t+1), if free then a (t+3) else a t, a (t+2), if free then a t else a (t+3)]

theorem four_injective (hR : ∀ p, p.1 ≠ (R p).1) (i : I) {t : ℕ} (ht : t < n+2) (b : Bool) :
    Function.Injective (four R n i t b) := by
  have h01 := word_ne (n := n) (a := t) (b := t+1) hR i (by omega) (by omega) (by omega)
  have h02 := word_ne (n := n) (a := t) (b := t+2) hR i (by omega) (by omega) (by omega)
  have h03 := word_ne (n := n) (a := t) (b := t+3) hR i (by omega) (by omega) (by omega)
  have h12 := word_ne (n := n) (a := t+1) (b := t+2) hR i (by omega) (by omega) (by omega)
  have h13 := word_ne (n := n) (a := t+1) (b := t+3) hR i (by omega) (by omega) (by omega)
  have h23 := word_ne (n := n) (a := t+2) (b := t+3) hR i (by omega) (by omega) (by omega)
  intro a c
  cases b <;> fin_cases a <;> fin_cases c <;>
    simp [four,h01,h02,h03,h12,h13,h23,h01.symm,h02.symm,h03.symm,h12.symm,h13.symm,h23.symm]

/-- Price difference for a transposition on an unmarked path. -/
def shift (R : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ) (i : I) (t : ℕ) :=
  jump R c i t + jump R c i (t+1) - (leg R c i t + leg R c i (t+2))

theorem four_prices (R : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ)
    (hs : ∀ v w, c v w = c w v) (i : I) (t : ℕ) :
    pairPrice (four R n i t false) false c = jump R c i t + jump R c i (t+1) ∧
    pairPrice (four R n i t true) false c +
      c (four R n i t true 0) (four R n i t true 2) =
      leg R c i t + leg R c i (t+1) + leg R c i (t+2) ∧
    pairDelta (four R n i t false) c = - shift R c i t ∧
    pairDelta (four R n i t true) c = shift R c i t := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp [pairPrice,four,jump,leg,pairDelta,shift,hs (word R n i (t+2)) (word R n i t),
    hs (word R n i (t+1)) (word R n i t)] <;> ring

/-- The three steps at one position do not meet the three at another position. -/
def Spaced (S : Finset ℕ) : Prop := ∀ t ∈ S, ∀ v ∈ S, t < v → t+3 ≤ v

theorem Spaced.sum_le {S : Finset ℕ} (h : Spaced S) (ht : ∀ t ∈ S, t < n+2)
    (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    ∑ t ∈ S, (w t + w (t+1) + w (t+2)) ≤ ∑ t ∈ range (n+4), w t := by
  let f (p : ℕ × ℕ) := p.1 + p.2
  have hi : Set.InjOn f ↑(S ×ˢ range 3) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    simp only [mem_coe,mem_product,mem_range,f] at hab hcd he
    have hac : a = c := by
      have := h a hab.1 c hcd.1
      have := h c hcd.1 a hab.1
      omega
    exact Prod.ext hac (show b = d by omega)
  have hs : (S ×ˢ range 3).image f ⊆ range (n+4) := by
    intro t ht'
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp ht'
    simp only [mem_product,mem_range] at hp
    have := ht a hp.1
    rw [mem_range]
    simp only [f]
    omega
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hw i))
  rw [sum_image hi,sum_product]
  simp [f,sum_range_succ]

namespace CapRow

variable (d : CapRow R)

/-- Each transposition needs an unmarked path and its three consecutive edges. -/
def permits (n : ℕ) (i : I) (t : ℕ) : Prop :=
  t < n+2 ∧ d.u i = 1 ∧ d.straight n i t = 1 ∧ d.straight n i (t+1) = 1 ∧
    d.straight n i (t+2) = 1

/-- The row contains all the specified pairs and all the fixed middle edges. -/
theorem fits (i : I) {S : Finset ℕ} (h : Spaced S) (hp : ∀ t ∈ S, d.permits n i t)
    (F : Finset ℕ) (hf : ∀ a ∈ F, a < n+4 ∧ d.straight n i a = 1)
    (ha : ∀ t ∈ S, ∀ a ∈ F, a < t ∨ t+2 < a)
    (c : City I (n+2) → City I (n+2) → ℝ) (hc : ∀ u v, 0 ≤ c u v) :
    (if d.merges i then jump R c i 0 + jump R c i 1 else 0) +
      ((∑ t ∈ S, (leg R c i t + leg R c i (t+1) + leg R c i (t+2))) +
        ∑ a ∈ F, leg R c i a) ≤ d.price c i := by
  rw [price,add_comm]
  apply add_le_add
  · let w (t) := (d.straight n i t : ℝ) * leg R c i t
    let v (t) := if t ∈ F then 0 else w t
    have he : (∑ a ∈ range (n+4), v a) + (∑ a ∈ F, leg R c i a) =
        ∑ a ∈ range (n+4), w a := by
      have hsub : F ⊆ range (n+4) := fun a h => mem_range.mpr (hf a h).1
      have hleg : (∑ a ∈ F, leg R c i a) =
          ∑ a ∈ range (n+4), if a ∈ F then leg R c i a else 0 := by
        rw [sum_ite_mem,inter_eq_right.mpr hsub]
      rw [hleg,← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : a ∈ F
      · simp [v,w,h,(hf a h).2]
      simp [v,h]
    rw [← he]
    apply add_le_add_right
    have hv : ∀ t, 0 ≤ v t := by
      intro t
      unfold v w
      split
      · exact le_rfl
      exact mul_nonneg (by positivity) (hc _ _)
    refine le_trans (le_of_eq ?_) (h.sum_le (n := n) (fun t ht => (hp t ht).1) v hv)
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨_,_,h₀,h₁,h₂⟩ := hp t ht
    have hno (a : ℕ) (hlo : t ≤ a) (hhi : a ≤ t+2) : a ∉ F := fun h => by
      have := ha t ht a h
      omega
    simp [v,w,h₀,h₁,h₂,hno t le_rfl (by omega),hno (t+1) (by omega) (by omega),
      hno (t+2) (by omega) le_rfl]
  · have hnn (t) : 0 ≤ (d.across n i t : ℝ) * jump R c i t :=
      mul_nonneg (by positivity) (hc _ _)
    split
    next hm =>
      have ha : d.across n i 0 = 1 := by simp [across,hm.2.2.1]
      have hb : d.across n i 1 = 1 := by simp [across,hm.1,show 1 ≠ n+2 by omega]
      have hsub : range 2 ⊆ range (n+3) := range_mono (by omega)
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hnn t))
      simp [sum_range_succ,ha,hb]
    exact sum_nonneg fun t _ => hnn t

end CapRow

end
end RailBridge.Subdivision.Triangles
