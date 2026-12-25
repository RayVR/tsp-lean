import ThetaObstruction

/-!
# Binary flows with specified values on a theta

The edges off the theta connect all vertices other than the two
branch vertices. Parity at those two vertices is the only restriction
on the prescribed bits.
-/

namespace RailBridge.CycleClasses
open Finset Paired Binary

local notation "𝔽" => ZMod 2
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r s : V} {U : Fin 3 → Finset E}

private theorem away_from_two {L : Finset E}
    (hex : ∀ f : V → Bool, (∀ e ∉ L, f (g e).1 = f (g e).2) →
      ∀ u v, u ≠ r → u ≠ s → v ≠ r → v ≠ s → f u = f v)
    (x : E → 𝔽) (hr : (∑ e ∈ star g r, x e) = 0) (hs : (∑ e ∈ star g s, x e) = 0) :
    ∃ z : E → 𝔽, Flow g z ∧ ∀ e ∈ L, z e = x e := by
  let q v := ∑ e ∈ star g v, x e
  have hq (u : V → 𝔽) (hu : ∀ e ∈ univ \ L, Binary.diff g u e = 0) :
      ∑ v, q v * u v = 0 := by
    have ht : ∃ c : 𝔽, ∀ v, v ≠ r → v ≠ s → u v = c := by
      by_cases hn : ∃ w, w ≠ r ∧ w ≠ s
      · obtain ⟨w,hw,hw'⟩ := hn
        refine ⟨u w,fun v hv hv' => ?_⟩
        have he := hex (fun a => decide (u a = u w)) (by
          intro e he
          simp only [sub_eq_zero.mp (hu e (mem_sdiff.mpr ⟨mem_univ _,he⟩))]) v w hv hv' hw hw'
        simpa using he
      exact ⟨0,fun v h h' => (hn ⟨v,h,h'⟩).elim⟩
    obtain ⟨c,hc⟩ := ht
    have hsum : ∑ v, q v = 0 := sum_stars g x
    refine Eq.trans (b := (∑ v, q v) * c) ?_ (by rw [hsum,zero_mul])
    rw [sum_mul]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v = r
    · subst v; simp [q,hr]
    by_cases hv' : v = s
    · subst v; simp [q,hs]
    rw [hc v hv hv']
  obtain ⟨y,hy,hu⟩ := Uniform.marked_boundary (g := g) L q hq
  refine ⟨fun e => x e + y e,fun u => ?_,fun e he => by simp only [hy e he,add_zero]⟩
  simp only [add_mul,sum_add_distrib,hu,q,star_boundary,CharTwo.add_self_eq_zero]

/-- Specify one bit on all arms, except for the edges at the last branch. -/
theorem theta_bit
    (hc : ∀ v, (star g v).card = 3)
    (hrs : Disjoint (star g r) (star g s))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hr : ∀ i, (star g r ∩ U i).card = 1) (hs : ∀ i, (star g s ∩ U i).card = 1)
    (hex : ∀ f : V → Bool, (∀ e ∉ univ.biUnion U, f (g e).1 = f (g e).2) →
      ∀ u v, u ≠ r → u ≠ s → v ≠ r → v ≠ s → f u = f v)
    (j : Fin 3) :
    ∃ z : E → 𝔽, Flow g z ∧
      ∀ i e, e ∈ U i → z e = if i = j ∨ e ∈ star g s then 0 else 1 := by
  let x (e) := ∑ i : Fin 3, if e ∈ U i ∧ i ≠ j ∧ e ∉ star g s then (1 : 𝔽) else 0
  have hx (i) (e) (h : e ∈ U i) :
      x e = if i = j ∨ e ∈ star g s then 0 else 1 := by
    unfold x
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · by_cases hi : i = j <;> by_cases he : e ∈ star g s <;> simp [h,hi,he]
    intro k _ hk
    simp [disjoint_left.mp (hd i k (Ne.symm hk)) h]
  have h0 : ∑ e ∈ star g r, x e = 0 := by
    obtain ⟨y,hi,hy,hm⟩ := arm_ends (hc r) hd hr
    have hy' i : x (y i) = if i = j then 0 else 1 := by
      have hu : y i ∈ star g r ∩ U i := by rw [hm]; simp
      rw [hx i _ (mem_inter.mp hu).2]
      simp only [disjoint_left.mp hrs (mem_inter.mp hu).1,or_false]
    rw [← hy,sum_image hi.injOn,Fin.sum_univ_three]
    simp only [hy']
    fin_cases j <;> decide
  have h1 : ∑ e ∈ star g s, x e = 0 := by
    obtain ⟨y,hi,hy,hm⟩ := arm_ends (hc s) hd hs
    rw [← hy,sum_image hi.injOn]
    refine sum_eq_zero fun i _ => ?_
    have hu : y i ∈ star g s ∩ U i := by rw [hm]; simp
    rw [hx i _ (mem_inter.mp hu).2,if_pos (.inr (mem_inter.mp hu).1)]
  obtain ⟨z,hz,hs'⟩ := away_from_two hex x h0 h1
  exact ⟨z,hz,fun i e h => (hs' e (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)).trans (hx i e h)⟩

#print axioms theta_bit

end RailBridge.CycleClasses
