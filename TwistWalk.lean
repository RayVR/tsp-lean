import SquareWalk

/-!
# Costs and parity with independent orders of the ports

Each walk has one more edge at each mark of its color.
This edge is usually direct. If the two marks have the same color,
that walk can use each cross edge two times. Each other walk then has the direct pair.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    (a : Equiv.Perm (V × Bool)) (t : V × Bool → Bool)
    (g : V × Bool → Fin 3) (hg : ∀ p, g (a p) = g p)
    (k : V → Fin 3) (m : V → Bool) (hm : ∀ p : V × Bool, m p.1 → g p = k p.1)

include hg hm in
theorem twist_parity (s : Fin 3) (j : (V × Bool) × Bool) :
    (portDegree (squareCaps a t)
      (squareEdges a t
      (fun p => if m p.1 then k p.1 != s else (k p.1 == s) ^^ (g p == s))
      (fun p => !m p.1 && (k p.1 != s))) j :
      ZMod 2) = if g j.1 = s then 0 else 1 := by
  obtain ⟨p, b, rfl⟩ := sidePort_cases a t j
  have hl : (squareCaps a t).symm (sidePort a t p false) =
      sidePort a t (twin p) true := by
    apply (squareCaps a t).injective
    simp
  have hr : (squareCaps a t).symm (sidePort a t p true) = sidePort a t p false := by
    apply (squareCaps a t).injective
    simp
  have hx : g (sidePort a t p b).1 = g p := by unfold sidePort; split <;> simp [hg]
  rw [hx]
  have h₂ : (2 : ZMod 2) = 0 := by decide
  cases he : m p.1
  · cases b <;> by_cases hk : k p.1 = s <;> by_cases h : g p = s <;>
      simp [portDegree,hl,hr,hk,h,h₂,he]
  cases b <;> by_cases hk : k p.1 = s <;>
    simp [portDegree,hl,hr,hk,hm p he,h₂,he]

variable {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]
    (r : X) (L : V × Bool → List X) (hcover : ∀ x, ∃ i, x ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)

include hcover hL hg hm in
theorem twist_walk (s : Fin 3) (hc : Connected (fun j : (V × Bool) × Bool => (j.1, (squareCaps a t j).1))
      (squareEdges a t
      (fun p => if m p.1 then k p.1 != s else (k p.1 == s) ^^ (g p == s))
      (fun p => !m p.1 && (k p.1 != s)) ∪
      squareEdges a t
      (fun p => !m p.1 && (k p.1 == s) && (g p == s))
      (fun p => m p.1 && (k p.1 == s)))) :
    ∃ l, IsTour r l ∧
    ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      let w := fun j => c (portCity r L j) (portCity r L (squareCaps a t j))
      let u := fun p => w (sidePort a t p false)
      let v := fun p => w (sidePort a t p true)
      pathCost c r l r ≤
        (∑ p, (line c (L p) + if g p = s then line c (L p) else 0)) +
        ∑ p, (if m p.1 then (if k p.1 = s then 2 * v p else u p)
          else (if k p.1 = s then u p else v p) + (if g p = s then u p else 0)) := by
  let C := squareCaps a t
  let tag := fun j => (j.1, (C j).1)
  let link := fun j => (portCity r L j, portCity r L (C j))
  let S := squareEdges a t
      (fun p => if m p.1 then k p.1 != s else (k p.1 == s) ^^ (g p == s))
      (fun p => !m p.1 && (k p.1 != s))
  let F := squareEdges a t
      (fun p => !m p.1 && (k p.1 == s) && (g p == s))
      (fun p => m p.1 && (k p.1 == s))
  let B := univ.filter fun p => g p = s
  have hloc (j) : (link j).1 ∈ L (tag j).1 ∧ (link j).2 ∈ L (tag j).2 :=
    ⟨portCity_mem r L hL j, portCity_mem r L hL (C j)⟩
  have hp (j) : (portDegree C S j : ZMod 2) = if j.1 ∈ B then 0 else 1 := by
    simpa [B] using twist_parity a t g hg k m hm s j
  obtain ⟨l,hl,he⟩ := fixed_walk r L hcover hL tag link hloc Bᶜ S F
    (fun f => factor_parity C S B hp (f ∘ portCity r L)) hc
  refine ⟨l,hl,?_⟩
  intro c hsym h0 ht w u v
  have hi := he c hsym h0 ht
  rw [compl_compl] at hi
  change pathCost c r l r ≤ _ + (∑ j ∈ S, w j) + 2 * ∑ j ∈ F, w j at hi
  simp only [B, sum_filter,S,F,squareEdge_sum] at hi
  apply hi.trans_eq
  rw [← sum_add_distrib, add_assoc, mul_sum, ← sum_add_distrib]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun p _ => ?_
  cases he : m p.1 <;> by_cases hk : k p.1 = s <;> by_cases h : g p = s <;>
    simp [hk,h,u,v,he] <;> ring

include hcover hL hg hm in
theorem twist_tours (hc : ∀ s, Connected (fun j : (V × Bool) × Bool => (j.1, (squareCaps a t j).1))
      (squareEdges a t
      (fun p => if m p.1 then k p.1 != s else (k p.1 == s) ^^ (g p == s))
      (fun p => !m p.1 && (k p.1 != s)) ∪
      squareEdges a t
      (fun p => !m p.1 && (k p.1 == s) && (g p == s))
      (fun p => m p.1 && (k p.1 == s)))) :
    ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
      ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
          4 * ((∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2) := by
  choose l hl hw using fun s => twist_walk a t g hg k m hm r L hcover hL s (hc s)
  refine ⟨l 0,l 1,l 2,hl 0,hl 1,hl 2,?_⟩
  intro c hs hz ht
  have h := sum_le_sum (s := univ) fun s _ => hw s c hs hz ht
  let w := fun j => c (portCity r L j) (portCity r L (squareCaps a t j))
  let u := fun p => w (sidePort a t p false)
  let v := fun p => w (sidePort a t p true)
  have hc' : portSum r L (squareCaps a t) c = ∑ p, (u p + v p) := sidePort_sum a t w
  change (∑ s, pathCost c r (l s) r) ≤
    ∑ s, ((∑ p, (line c (L p) + if g p = s then line c (L p) else 0)) +
    ∑ p, (if m p.1 then (if k p.1 = s then 2 * v p else u p)
          else (if k p.1 = s then u p else v p) + (if g p = s then u p else 0))) at h
  rw [Fin.sum_univ_three,sum_add_distrib,sum_comm,
    sum_comm (f := fun s p => (if m p.1 then (if k p.1 = s then 2 * v p else u p)
          else (if k p.1 = s then u p else v p) + (if g p = s then u p else 0)))] at h
  rw [hc']
  apply h.trans_eq
  rw [mul_add,mul_sum,← mul_div_assoc,mul_sum,sum_div]
  congr 1
  · refine sum_congr rfl fun p _ => ?_
    simp [sum_add_distrib]
    ring
  refine sum_congr rfl fun p _ => ?_
  have he (s) : (if k p.1 = s then u p else v p) =
      (if k p.1 = s then u p - v p else 0) + v p := by split <;> ring
  have he' (s) : (if k p.1 = s then 2 * v p else u p) =
      (if k p.1 = s then 2 * v p - u p else 0) + u p := by split <;> ring
  cases hb : m p.1 <;> simp [he,he',sum_add_distrib] <;> ring

#print axioms twist_tours

end
end RailBridge
