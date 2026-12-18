import SquarePrices
import PhaseWalk
import Mathlib.Data.Fintype.Sum

/-!
# Four positions for each parity class

Put each zero class in one position of its parity. The neighbors at
distance three extend to the vacant positions. Each pair at distance
four has complementary sets of neighbors after the extension.
-/

namespace FractionalCuts
open Finset CutObjectives

noncomputable section

variable {V : Type} {x : V → V → ℝ} {d : V → V → ℕ} {p : V → Bool}

/-- Each zero class has one occupied position. -/
theorem phase_slots [Fintype V] [DecidableEq V] [Nonempty V] (hx : SubtourFeasible x)
    (hs : ∀ u v, d u v = d v u) (hd : ∀ u, d u u = 0)
    (ht : ∀ u v w, d u w ≤ d u v + d v w)
    (hp : ∀ u v, d u v % 2 = if p u = p v then 0 else 1)
    (hf : objective (fun u v ↦ (d u v : ℝ)) x < 10) (q : Bool) :
    ∃ a : Fin 4 → Option V, (∀ i u, a i = some u → p u = q) ∧
      (∀ i j u v, a i = some u → a j = some v → i ≠ j → 0 < d u v) ∧
      ∀ z, p z = q → ∃ i u, a i = some u ∧ d z u = 0 := by
  obtain ⟨A,hsep,hA,hcov⟩ := exists_phase_representatives d p q hs hd
  have hcard := hx.phase_class_card_four hs hd ht hp hf q A hA hsep
  let f : (↥A ⊕ Fin (4 - A.card)) ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]; omega)
  let a (i : Fin 4) := Sum.elim (fun u : ↥A => some u.val) (fun _ => none) (f.symm i)
  have hloc {i u} (h : a i = some u) : ∃ hu : u ∈ A, i = f (.inl ⟨u,hu⟩) := by
    obtain ⟨z,rfl⟩ := f.surjective i
    rcases z with v | k
    · simp [a] at h
      subst u
      exact ⟨v.property,rfl⟩
    simp [a] at h
  refine ⟨a,fun _ u h => hA u (hloc h).choose,?_,?_⟩
  · intro i j u v hi hj hij
    obtain ⟨hu,rfl⟩ := hloc hi
    obtain ⟨hv,rfl⟩ := hloc hj
    exact hsep u hu v hv (by rintro rfl; exact hij rfl)
  intro z hz
  obtain ⟨u,hu,hdz⟩ := hcov z hz
  exact ⟨f (.inl ⟨u,hu⟩),u,by simp [a],hdz⟩

private theorem match_four (a : Fin 4 → Option V)
    (hs : ∀ u v, d u v = d v u) (hd : ∀ u, d u u = 0)
    (hz : ∀ u v w, d u v = 4 → d u w = 4 → d v w = 0)
    (hsep : ∀ i j u v, a i = some u → a j = some v → i ≠ j → 0 < d u v) :
    (∀ i j, farSlots d 4 a a i j → farSlots d 4 a a j i) ∧
    (∀ i, ¬ farSlots d 4 a a i i) ∧
    ∀ i j k, farSlots d 4 a a i j → farSlots d 4 a a i k → j = k := by
  refine ⟨?_,?_,?_⟩
  · rintro i j ⟨u,v,hi,hj,h⟩
    exact ⟨v,u,hj,hi,(hs v u).trans h⟩
  · rintro i ⟨u,v,hi,hj,h⟩
    have := Option.some.inj (hi.symm.trans hj)
    subst v
    simp [hd] at h
  rintro i j k ⟨u,v,hi,hj,h⟩ ⟨s,w,hi',hk,h'⟩
  have := Option.some.inj (hi.symm.trans hi')
  subst s
  by_contra hne
  exact (hsep _ _ _ _ hj hk hne).ne' (hz _ _ _ h h')

private theorem cross_comp {u v w : V}
    (hs : ∀ u v, d u v = d v u)
    (ht : ∀ u v w, d u w ≤ d u v + d v w)
    (hp : ∀ u v, d u v % 2 = if p u = p v then 0 else 1)
    (hm : ∀ u v, d u v ≤ 4)
    (hn : ∀ u v w, d u v = 4 → d u w = 3 → d v w ≠ 3)
    (huv : d u v = 4) (hu : p u ≠ p w) (hv : p v ≠ p w) :
    d u w = 3 ↔ d v w ≠ 3 := by
  refine ⟨hn u v w huv,?_⟩
  intro h
  have h₁ := hp u w
  have h₂ := hp v w
  rw [if_neg hu] at h₁
  rw [if_neg hv] at h₂
  have ht' := ht u w v
  rw [hs w v] at ht'
  have := hm u w
  have := hm v w
  omega

/-- Extend the distance-three relation to all positions. The extension gives
complementary neighbors for distance four in each parity class. -/
theorem SubtourFeasible.complete_slots [Fintype V] [DecidableEq V] (hx : SubtourFeasible x)
    (hs : ∀ u v, d u v = d v u) (hd : ∀ u, d u u = 0)
    (ht : ∀ u v w, d u w ≤ d u v + d v w)
    (hp : ∀ u v, d u v % 2 = if p u = p v then 0 else 1)
    (hf : objective (fun u v ↦ (d u v : ℝ)) x < 10)
    (a b : Fin 4 → Option V)
    (hA : ∀ i u, a i = some u → p u = false)
    (hB : ∀ i u, b i = some u → p u = true)
    (ha : ∀ i j u v, a i = some u → a j = some v → i ≠ j → 0 < d u v)
    (hb : ∀ i j u v, b i = some u → b j = some v → i ≠ j → 0 < d u v)
    (h : SquareRules (farSlots d 3 a b)) :
    ∃ T, SquareRules T ∧
      (∀ i j, farSlots d 3 a b i j → T i j) ∧
      (∀ i j, farSlots d 4 a a i j → ∀ k, T i k ↔ ¬ T j k) ∧
      (∀ i j, farSlots d 4 b b i j → ∀ k, T k i ↔ ¬ T k j) := by
  classical
  let A := univ.filter fun i => ∃ u, a i = some u
  let B := univ.filter fun i => ∃ u, b i = some u
  have hmemA {i u} (hi : a i = some u) : i ∈ A := mem_filter.mpr ⟨mem_univ _,u,hi⟩
  have hmemB {i u} (hi : b i = some u) : i ∈ B := mem_filter.mpr ⟨mem_univ _,u,hi⟩
  have heq {i j u v} (hi : a i = some u) (hj : b j = some v) :
      farSlots d 3 a b i j ↔ d u v = 3 := by simp [farSlots,hi,hj]
  have hphase {i j u v} (hi : a i = some u) (hj : b j = some v) : p u ≠ p v := by
    rw [hA _ _ hi,hB _ _ hj]
    decide
  have hz := hx.distance_four_zero hs hd ht hp hf
  have hm := hx.phase_diameter_four hs hd ht hp hf
  have hn := hx.four_three_not_three hs hd ht hp hf
  obtain ⟨asym,adiag,amatch⟩ := match_four a hs hd hz ha
  obtain ⟨bsym,bdiag,bmatch⟩ := match_four b hs hd hz hb
  obtain ⟨R,hR,hB',hra⟩ := h.complete_columns B (farSlots d 4 a a) asym adiag amatch (by
    rintro i j ⟨u,v,hi,hj,huv⟩ k hk
    obtain ⟨w,hw⟩ := (mem_filter.mp hk).2
    rw [heq hi hw,heq hj hw]
    exact cross_comp hs ht hp hm hn huv (hphase hi hw) (hphase hj hw))
  obtain ⟨Q,hQ,hA',hqb⟩ := hR.transpose.complete_columns A (farSlots d 4 b b)
    bsym bdiag bmatch (by
      rintro i j ⟨u,v,hi,hj,huv⟩ k hk
      obtain ⟨w,hw⟩ := (mem_filter.mp hk).2
      rw [hB' _ _ (hmemB hi),hB' _ _ (hmemB hj),heq hw hi,heq hw hj,hs w u,hs w v]
      exact cross_comp hs ht hp hm hn huv (hphase hw hi).symm (hphase hw hj).symm)
  refine ⟨_,hQ.transpose,?_,?_,hqb⟩
  · rintro i j ⟨u,v,hi,hj,hdist⟩
    exact (hA' _ _ (hmemA hi)).mpr ((hB' _ _ (hmemB hj)).mpr ⟨u,v,hi,hj,hdist⟩)
  rintro i j ⟨u,v,hi,hj,hdist⟩ k
  rw [hA' _ _ (hmemA hi),hA' _ _ (hmemA hj)]
  exact hra _ _ ⟨u,v,hi,hj,hdist⟩ k

#print axioms phase_slots
#print axioms SubtourFeasible.complete_slots

end
end FractionalCuts
