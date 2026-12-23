import TerminalSearch.Tier

/-!
# A price allowance at each vertex
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}


/-- Count the retained edges to vertices at this level or below it. -/
def earlierDegree (g : E → V × V) (P : Finset E) (l : V → ℝ) (v : V) : ℕ :=
  (star g v ∩ (P ∩ inside g (univ.filter fun u => l u ≤ l v))).card

variable {p l : V → ℝ} {R A : Finset E}

/-- Charge each selected edge to its highest level. -/
theorem price_one_tier
    (hne : W.Nonempty) (hW : ∀ v ∈ W, U = univ.filter fun u => l u ≤ l v)
    (he : A ⊆ P ∩ inside g U) (hr : R ⊆ A)
    (hcnt : 2 * (A.card + 2 * R.card) +
        (∑ v ∈ W, (star g v ∩ (P ∩ inside g U)).card) ≤ 8 * W.card)
    (hm : ∀ u v, l u ≤ l v → p u ≤ p v)
    (hp : ∀ v, 0 ≤ p v)
    (w : E → ℝ) (hw : ∀ e ∈ P, w e ≤ max (p (g e).1) (p (g e).2)) :
    2 * ((∑ e ∈ A, w e) + 2 * ∑ e ∈ R, w e) ≤
      ∑ v ∈ W, (8 - (earlierDegree g P l v : ℝ)) * p v := by
  obtain ⟨r,hrW⟩ := hne
  have const (v) (hv : v ∈ W) : p v = p r := by
    have hsv : v ∈ U := by rw [hW v hv]; simp
    have hsr : r ∈ U := by rw [hW r hrW]; simp
    rw [hW r hrW] at hsv
    rw [hW v hv] at hsr
    exact le_antisymm (hm _ _ (mem_filter.mp hsv).2) (hm _ _ (mem_filter.mp hsr).2)
  have hw' (e) (hea : e ∈ A) : w e ≤ p r := by
    obtain ⟨hep,heU⟩ := mem_inter.mp (he hea)
    rw [hW r hrW] at heU
    obtain ⟨hx,hy⟩ := mem_inside.mp heU
    exact (hw e hep).trans (max_le (hm _ _ (mem_filter.mp hx).2)
      (hm _ _ (mem_filter.mp hy).2))
  have hA : (∑ e ∈ A, w e) ≤ (A.card : ℝ) * p r := by
    simpa using sum_le_sum hw'
  have hR : (∑ e ∈ R, w e) ≤ (R.card : ℝ) * p r := by
    simpa using sum_le_sum (s := R) fun e he => hw' e (hr he)
  let k (v : V) := (star g v ∩ (P ∩ inside g U)).card
  have hnat : (2:ℝ) * (A.card + 2 * (R.card : ℝ)) + ∑ v ∈ W, (k v : ℝ) ≤ 8 * W.card := by
    exact_mod_cast hcnt
  rw [sum_congr rfl (g := fun v => (8 - (k v : ℝ)) * p r) (by
    intro v hv
    rw [const v hv]
    unfold earlierDegree k
    rw [← hW v hv]),← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [hA,hR,mul_le_mul_of_nonneg_right hnat (hp r)]

#print axioms price_one_tier



variable {r : V}

/-- The highest level includes every vertex tied with its maximum, except the root. -/
theorem highest_tier (hr : r ∈ U) (hmin : ∀ v, l r ≤ l v)
    (hdown : ∀ v ∈ U, v ≠ r → ∀ u, l u ≤ l v → u ∈ U)
    (hne : (U.erase r).Nonempty) :
    ∃ W : Finset V, W.Nonempty ∧ r ∉ W ∧ W ⊂ U ∧
      (∀ v ∈ W, U = univ.filter fun u => l u ≤ l v) ∧
      (∀ v ∈ U \ W, v ≠ r → ∀ u, l u ≤ l v → u ∈ U \ W) := by
  obtain ⟨v,hv,hmax⟩ := exists_max_image (U.erase r) l hne
  have htop (x) (hx : x ∈ U) : l x ≤ l v := by
    by_cases h : x = r
    · rw [h]; exact hmin v
    exact hmax x (mem_erase.mpr ⟨h,hx⟩)
  have he : U = univ.filter fun x => l x ≤ l v := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨htop x, hdown v (mem_erase.mp hv).2 (mem_erase.mp hv).1 x⟩
  let W := (U.erase r).filter fun x => l x = l v
  have hnr : r ∉ W := fun h => not_mem_erase _ _ (mem_filter.mp h).1
  refine ⟨W,⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩,hnr,⟨(filter_subset _ _).trans (erase_subset _ _),
    fun h => hnr (h hr)⟩,?_,?_⟩
  · intro x hx
    rw [(mem_filter.mp hx).2]
    exact he
  intro x hx hxr u hu
  have xu := (mem_sdiff.mp hx).1
  have hlt : l x < l v := lt_of_le_of_ne (htop x xu)
    (fun eq => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_erase.mpr ⟨hxr,xu⟩,eq⟩))
  exact mem_sdiff.mpr ⟨hdown x xu hxr u hu,fun h =>
    (hu.trans_lt hlt).ne (mem_filter.mp h).2⟩

theorem joins_lower (hr : r ∈ U) (hmin : ∀ v, l r ≤ l v)
    (hdown : ∀ v ∈ U, v ≠ r → ∀ u, l u ≤ l v → u ∈ U)
    (hj : ∀ v, Joins g P (univ.filter fun u => l u ≤ l v)) :
    Joins g P U := by
  by_cases hne : (U.erase r).Nonempty
  · obtain ⟨W,⟨v,hv⟩,_,_,h,_⟩ := highest_tier hr hmin hdown hne
    rw [h v hv]
    exact hj v
  have hv (v) (h : v ∈ U) : v = r := by
    by_contra hnr
    exact hne ⟨v,mem_erase.mpr ⟨hnr,h⟩⟩
  intro x hx y hy
  rw [hv x hx,hv y hy]

#print axioms highest_tier
#print axioms joins_lower

end
end RailBridge.Paired
