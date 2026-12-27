import Rungs.Core
import OddEndpointSet

/-!
# A switch on each edge repairs the two layers
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}
    {I : Type} [Fintype I]

abbrev City (V : Type) := V × 𝔽

def diff (f : City V → 𝔽) (v : V) : 𝔽 := f (v,0) + f (v,1)

def parity {W : Type} (f : W → 𝔽) (L : I → W × W) :=
  ∑ i, (f (L i).1 + f (L i).2)

def price {W : Type} (c : W → W → ℝ) (L : I → W × W) :=
  ∑ i, c (L i).1 (L i).2

theorem twice (z : 𝔽) : z + z = 0 := by revert z; decide

theorem layers {A : Type} [AddCommMonoid A] (w : 𝔽 → A) :
    ∑ z, w z = w 0 + w 1 := by
  rw [show (univ : Finset 𝔽) = {0,1} by decide,sum_pair (by decide : (0 : 𝔽) ≠ 1)]

/-- On even fibres, the odd vertices give one terminal set on the base. -/
theorem fibre_terminals (L : I → City V × City V)
    (hpair : ∀ q : V → 𝔽, parity (q ∘ Prod.fst) L = 0)
    (hside : parity Prod.snd L = 0) :
    ∃ S : Finset V, Even S.card ∧ ∀ f, parity f L = ∑ v ∈ S, diff f v := by
  obtain ⟨U,_,hu,_⟩ := FractionalCuts.odd_endpoint_set L
  let S := univ.filter fun v => (v,(1 : 𝔽)) ∈ U
  have hs (f : City V → 𝔽) : parity f L = ∑ v ∈ S, diff f v := by
    let q := fun v => f (v,0)
    have hq : (∑ u ∈ U, q u.1) = 0 := (hu (q ∘ Prod.fst)).symm.trans (hpair q)
    unfold parity
    rw [hu,← add_zero (∑ u ∈ U, f u),← hq,← sum_add_distrib]
    have he : (∑ u ∈ U, (f u + q u.1)) = ∑ u, if u ∈ U then f u + q u.1 else 0 :=
      by rw [← sum_filter]; simp
    rw [he,Fintype.sum_prod_type]
    simp [S,layers,diff,q,twice,sum_filter,add_comm]
  refine ⟨S,ZMod.eq_zero_iff_even.mp ?_,hs⟩
  simpa [diff] using (hs Prod.snd).symm.trans hside

theorem half_join (hg : Core g) (S : Finset V) (hs : Even S.card)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ D : Finset E, (∀ q : V → 𝔽,
      (∑ e ∈ D, (q (g e).1 + q (g e).2)) = ∑ v ∈ S, q v) ∧
      2 * (∑ e ∈ D, w e) ≤ ∑ e, w e := by
  have hcut (U : Finset V) (h : Odd (U ∩ S).card) :
      1 ≤ ∑ e, (1/2 : ℝ) * jump (decide ((g e).1 ∈ U)) (decide ((g e).2 ∈ U)) := by
    have hn : PathSubtour.Nonconstant (fun v => decide (v ∈ U)) := by
      obtain ⟨x,hx⟩ := card_pos.mp h.pos
      obtain ⟨y,_,hy⟩ : ∃ y ∈ S, y ∉ U := by
        by_contra! he
        rw [inter_eq_right.mpr (fun i => he i)] at h
        exact (Nat.not_even_iff_odd.mpr h) hs
      exact ⟨x,y,by simp [(mem_inter.mp hx).1,hy]⟩
    have hb : (2:ℝ) ≤ boundary g (fun v => decide (v ∈ U)) := by exact_mod_cast hg.cuts _ hn
    rw [← mul_sum,← Nat.cast_sum]
    unfold boundary at hb
    linarith
  obtain ⟨D,he,hp⟩ := Paired.weighted_parity_set hg.loopless S
    (fun _ => 1/2) (fun _ => by norm_num) hcut w hw
  rw [← mul_sum] at hp
  exact ⟨D,he,by linarith⟩

#print axioms fibre_terminals
#print axioms half_join

/-- Choose one of the two rows on every base edge.
A change at an edge toggles the four vertices over its ends. -/
theorem switch_rows (hg : Core g)
    (L : E → Bool → I → City V × City V)
    (hpair : ∀ b : E → Bool, ∀ q : V → 𝔽,
      (∑ e, parity (q ∘ Prod.fst) (L e (b e))) = 0)
    (hside : ∀ b : E → Bool, (∑ e, parity Prod.snd (L e (b e))) = 0)
    (hswitch : ∀ e a f, parity f (L e (!a)) =
      parity f (L e a) + (diff f (g e).1 + diff f (g e).2))
    (c : City V → City V → ℝ) :
    ∃ b : E → Bool, (∀ f, (∑ e, parity f (L e (b e))) = 0) ∧
      2 * (∑ e, price c (L e (b e))) ≤ ∑ e, (price c (L e false) + price c (L e true)) := by
  let a (e : E) := decide (price c (L e true) ≤ price c (L e false))
  let w (e : E) := price c (L e (!a e)) - price c (L e (a e))
  have hw (e : E) : 0 ≤ w e := by
    unfold w a
    by_cases h : price c (L e true) ≤ price c (L e false)
    · simp [h]
    simp [h,le_of_not_ge h]
  let A : E × I → City V × City V := fun p => L p.1 (a p.1) p.2
  have hA (f) : parity f A = ∑ e, parity f (L e (a e)) := Fintype.sum_prod_type _
  obtain ⟨S,hs,hu⟩ := fibre_terminals A
    (fun q => (hA _).trans (hpair a q)) ((hA _).trans (hside a))
  obtain ⟨D,hd,hp⟩ := half_join hg S hs w hw
  let b (e : E) := if e ∈ D then !a e else a e
  refine ⟨b,fun f => ?_,?_⟩
  · have hx (e : E) : parity f (L e (b e)) = parity f (L e (a e)) +
        if e ∈ D then diff f (g e).1 + diff f (g e).2 else 0 := by
      by_cases h : e ∈ D <;> simp [b,h,hswitch]
    simp_rw [hx]
    rw [sum_add_distrib,← hA,hu,← sum_filter,filter_mem_eq_inter,univ_inter,hd,twice]
  have hx (e : E) : price c (L e (b e)) = price c (L e (a e)) +
      if e ∈ D then w e else 0 := by
    by_cases h : e ∈ D <;> simp [b,h,w]
  have hy (e : E) : price c (L e false) + price c (L e true) =
      2 * price c (L e (a e)) + w e := by
    unfold w
    cases a e <;> simp <;> ring
  simp_rw [hx,hy]
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,← mul_sum]
  linarith

#print axioms switch_rows

end
end RailBridge.Rungs
