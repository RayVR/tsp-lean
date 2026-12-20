import FiveWalk
import FiveAverage

/-!
# A tour bound for a specified matching

Number each pentagon from the matched port. The cost bound includes the price of each attachment.
-/

namespace CircuitSwitch

open Finset RailBridge RailMixture TSPRealTours

noncomputable section

variable {I E W : Type}

def sidePrice (p : (E × Bool) ≃ (I × Fin 5)) (r : W) (L : E → List W) (c : W → W → ℝ)
    (i : I) (k : Fin 5) : ℝ :=
  c (portCity r L (p.symm (i,k))) (portCity r L (p.symm (i,k+1)))

theorem sum_sidePrice [Fintype I] [Fintype E] (p : (E × Bool) ≃ (I × Fin 5))
    (C : Equiv.Perm (E × Bool)) (hc : ∀ z, p (C z) = ((p z).1,(p z).2 + 1))
    (r : W) (L : E → List W) (c : W → W → ℝ) :
    (∑ i, ∑ k, sidePrice p r L c i k) = portSum r L C c := by
  let w := fun z : I × Fin 5 => sidePrice p r L c z.1 z.2
  rw [← Fintype.sum_prod_type' (sidePrice p r L c)]
  change (∑ z, w z) = _
  rw [← Equiv.sum_comp p w]
  refine sum_congr rfl fun z _ => ?_
  simp only [w,sidePrice,← hc,Prod.mk.eta,Equiv.symm_apply_apply]

variable [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Nontrivial W]

theorem Marked.tour {p : (E × Bool) ≃ (I × Fin 5)} {a : I → Fin 5} {M : Finset E}
    (hm : Marked (rotate p a) M)
    (r : W) (L : E → List W) (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (c : W → W → ℝ) (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v z, c u z ≤ c u v + c v z)
    (A : ℝ) (hs : ∀ w : I × Fin 5 → ℝ,
      (∀ i k, w (i,k) = sidePrice p r L c i (a i + k)) →
      ∃ d F, Connected (tags (rotate p a)) (sides d ∪ F) ∧
        (∑ z ∈ sides d, w z) + 2 * (∑ z ∈ F, w z) ≤ A) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (∑ e, line c (L e)) + (∑ e ∈ M, line c (L e)) + A := by
  let q := rotate p a
  let link := fun z : I × Fin 5 => (portCity r L (q z),portCity r L (q (z.1,z.2 + 1)))
  let w := fun z => c (link z).1 (link z).2
  have hw (i k) : w (i,k) = sidePrice p r L c i (a i + k) := by
    simp [w,link,q,rotate,sidePrice,add_assoc]
  have hloc (z) : (link z).1 ∈ L (tags q z).1 ∧ (link z).2 ∈ L (tags q z).2 :=
    ⟨portCity_mem r L hL _,portCity_mem r L hL _⟩
  obtain ⟨d,F,hF,hcost⟩ := hs w hw
  obtain ⟨l,hl,hwalk⟩ := fixed_walk r L hcover hL (tags q) link hloc Mᶜ (sides d) F
    (fun f => hm.side_parity d (f ∘ portCity r L)) hF
  refine ⟨l,hl,?_⟩
  have h := hwalk c cs cz ct
  rw [compl_compl,add_assoc] at h
  exact h.trans (add_le_add le_rfl hcost)

#print axioms sum_sidePrice
#print axioms Marked.tour

end
end CircuitSwitch

/-!
## Four thirds for a family of pentagons

Each matching leaves four single rails at each pentagon.
A cut with two colors and even counts at each site must split three or more sites.
Each rail occurs in at most one third of the matchings.
-/

namespace CircuitSwitch

open Finset RailBridge RailBridge.Subdivision RailMixture FractionalCuts
open TourCertificate TSPRealTours

variable {I E W J : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W]

omit [DecidableEq I] [Fintype I] [Fintype E] [DecidableEq E] in
theorem distinct_rails (p : (E × Bool) ≃ (I × Fin 5))
    (C : Equiv.Perm (E × Bool)) (hc : ∀ z, p (C z) = ((p z).1,(p z).2 + 1))
    (hl : ∀ e, (p (e,false)).1 ≠ (p (e,true)).1) (z : E × Bool) : z.1 ≠ (C z).1 := by
  let i := (p z).1
  let k := (p z).2
  have h := (CyclePorts.port_injective p hl i).ne
    (show k ≠ k+1 by exact (show ∀ t : Fin 5, t ≠ t + 1 by decide) k)
  simpa only [i,k,← hc,Prod.mk.eta,Equiv.symm_apply_apply] using h

/-- A perfect matching with the required cut property on the remaining rails. -/
def Suitable (p : (E × Bool) ≃ (I × Fin 5)) (M : Finset E) : Prop :=
  ∃ a : I → Fin 5, (∀ i k, (p.symm (i,k)).1 ∈ M ↔ k = a i) ∧
    Protected (active (rotate p a))

variable (p : (E × Bool) ≃ (I × Fin 5))
    (C : Equiv.Perm (E × Bool)) (hc : ∀ z, p (C z) = ((p z).1,(p z).2 + 1))
    (hl : ∀ e, (p (e,false)).1 ≠ (p (e,true)).1)
    [Fintype J] [Nonempty J] (M : J → Finset E)
    (hm : ∀ j, Suitable p (M j))
    (hf : ∀ e, 3 * (univ.filter fun j => e ∈ M j).card ≤ Fintype.card J)

include hc hm hf

theorem pentagon_metric [Nontrivial W] (r : W) (L : E → List W)
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (c : W → W → ℝ) (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v z, c u z ≤ c u v + c v z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      4/3 * ((∑ e, line c (L e)) + portSum r L C c / 2) := by
  obtain ⟨e,_⟩ := hcover r
  letI : Nonempty I := ⟨(p (e,false)).1⟩
  have hn (u v) : 0 ≤ c u v := by
    have h := ct u v u
    rw [cz,cs v u] at h
    linarith
  choose a ha hs using hm
  obtain ⟨j,hj⟩ := one_matching p M a ha hf (fun e => line c (L e))
    (fun e => line_nonneg c hn (L e)) (sidePrice p r L c) (fun _ _ => hn _ _)
  rw [sum_sidePrice p C hc] at hj
  have hmark := rotate_marked p (a j) (ha j)
  obtain ⟨l,h,hcost⟩ := hmark.tour r L hcover hL c cs cz ct
    (∑ i, charge (price (sidePrice p r L c i) (a j i) false)
      (price (sidePrice p r L c i) (a j i) true)) (fun w hw => by
        simpa only [price, fee, hw, zero_add, add_zero] using hmark.switches (hs j) w)
  exact ⟨l,h,by linarith only [hcost,hj]⟩

include hl

/-- One list of tours works for all symmetric metrics. The walks have exact counts. -/
theorem pentagon_expansion (r : W) (L : E → List W) (hall : ∀ e, (L e).Nodup)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (hcard : 3 ≤ Fintype.card W) :
    ∃ x : W → W → ℝ, SubtourFeasible x ∧
      (∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L C c / 2) ∧
      ∃ t : ℕ, 0 < t ∧ EqualTours r x t ∧ ∃ F : Fin (3*t) → W → W → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * t * x u v := by
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hd := distinct_rails p C hc hl
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨a,ha,hs⟩ := hm j
  have hr (i k) : C (rotate p a (i,k)) = rotate p a (i,k+1) := by
    apply p.injective
    simp [hc,rotate,add_assoc]
  have h4 := (rotate_marked p a ha).four hs hl C hr
  exact CyclePorts.expansion_of_bound C hd h4 r L hall hdisj hcover hL hcard
    (pentagon_metric p C hc M hm hf r L hcover hL)

#print axioms pentagon_metric
#print axioms pentagon_expansion

end CircuitSwitch
