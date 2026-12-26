import LineEdgeRank
import CornerPrices
import MarkedSplitCover

/-!
# Prices on a cubic line graph

A matching cover gives the uniform split law at the root without a spacing condition.
With the separation condition, the cover gives two more laws. Each permits a monochromatic root.
All other vertices have uniform split probabilities in each of these three laws.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Paired RailBridge.Subdivision
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (Option V × Bool)}
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : Option V × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hsize : 3 < Fintype.card (Option V))

include hR htri in
private theorem line_order (v : Option V) :
    Function.Injective (incidence R v) ∧
      univ.image (incidence R v) = Paired.star (edge R) v := by
  unfold edge
  rw [rotation_star hR]
  obtain ⟨_,_,_,hu,hc⟩ := LineCore.split hR v
  have he (p) : R.symm p = R (R p) := R.injective (by rw [R.apply_symm_apply,htri])
  have hm : univ.image (incidence R v) = LineCore.incident R v := by
    rw [← hu]
    ext p
    simp [Fin.exists_fin_succ,incidence,LineCore.side,he,or_assoc]
    simp only [@eq_comm _ _ p,or_left_comm,or_comm,or_assoc]
  have hin : Set.InjOn (incidence R v) (↑(univ : Finset (Fin 4))) :=
    card_image_iff.mp (by rw [hm,hc]; simp)
  exact ⟨fun i j hij => hin (mem_univ i) (mem_univ j) hij,hm⟩

private theorem parity_of_ports {E : Type} [DecidableEq E]
    {a : Fin 4 → E} {S : Finset E} {p : Pattern} {x : E → Bool}
    (ha : Function.Injective a ∧ univ.image a = S)
    (hx : ∀ j, parity p j = x (a j)) : Even (∑ e ∈ S, (x e).toNat) := by
  rw [← ha.2,sum_image ha.1.injOn]
  simp only [← hx,Fin.sum_univ_four,Nat.even_iff]
  clear ha hx
  revert p
  decide

include hR htri h3 hsize in
theorem line_edge_law {k : ℕ} {D : Fin (3*k) → Finset (Option V)}
    (hk : 0 < k) (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (s : Fin 3)
    (hsep : s ≠ 0 → ∀ i, i ≠ none → ∀ j, none ∉ D j → i ∉ D j → separate R (D j) none i)
    {A B C : V → Option V × Bool}
    (hm : ∀ i, A i ∈ Paired.star (edge R) (some i) ∧ B i ∈ Paired.star (edge R) (some i) ∧
      C i ∈ Paired.star (edge R) (some i) ∧ A i ≠ B i ∧ A i ≠ C i ∧ B i ≠ C i) :
    EdgeLaw (edge R) A B C (incidence R none) (cornerState s) := by
  have hdist := distinct_marks hR htri h3 hsize hd
  obtain ⟨t,ht,htp⟩ := root_law hk htri hd hfreq hdist none s
    Prod.snd (fun _ => rfl) (fun _ => rfl)
  choose m hmp he using fun i : V =>
    root_child_law hk htri hd hfreq none s (some i) (by simp) Prod.snd
      (fun _ => rfl) (by
        rw [Fintype.sum_prod_type]
        exact sum_eq_zero fun j _ => separate_sign (hd j) none s (some i)
          (hdist j (some i)) (fun hs => hsep hs (some i) (by simp) j))
  let x := fun z : Fin (3*k) × (Option V → Bool) => rootBit R (D z.1) none s z.2
  have hr : ∀ z j, parity (t z) j = x z (incidence R none j) :=
    fun z j => (htp z j).trans (rootPorts_eq_incidence ..)
  have hi : ∀ i z j, parity (m i z) j = x z (incidence R (some i) j) :=
    fun i z j => (he i z j).trans (rootPorts_eq_incidence ..)
  have hn : Nonempty V := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_option] at hsize
    omega)
  let r := Classical.choice hn
  refine ⟨r,_,inferInstance,law,x,fun _ => by unfold law; positivity,total_law hk,?_,
    two_color_rank hR htri h3 hsize hk hd hfreq s r,?_,?_,ports_state ht hr⟩
  · intro z i
    cases i with
    | none => exact parity_of_ports (line_order hR htri none) (hr z)
    | some i => exact parity_of_ports (line_order hR htri (some i)) (hi i z)
  · intro i
    obtain ⟨ha,hb,_,hn,_,_⟩ := hm i
    exact (uniform_ports_sep (line_order hR htri (some i)).2 (hmp i) (hi i) ha hb hn).ge
  · intro i
    obtain ⟨ha,_,hc,_,hn,_⟩ := hm i
    exact (uniform_ports_sep (line_order hR htri (some i)).2 (hmp i) (hi i) ha hc hn).le

include hR htri h3 hsize in
/-- The three split costs satisfy the sum bound even when the root has a short cycle. -/
theorem line_split_prices {w : Option V × Bool → ℝ} (hw : ∀ e, 0 ≤ w e)
    (C : V → (Option V × Bool → Bool) → ℝ)
    (hC : ∀ v, StarPrice (Paired.star (edge R) (some v)) (C v)) :
    ∃ (x : Fin 3 → Option V × Bool → Bool) (H : Fin 3 → Finset (Option V × Bool)),
      (∀ j, Parity (edge R) (x j)) ∧
      (∀ j, cutState (x j ∘ incidence R none) = j.succ) ∧
      (∀ j v b, Connected (Paired.interior (edge R) v) (color (x j) b ∪ H j)) ∧
      (∑ j, (6 * (∑ e ∈ H j, w e) + (∑ v, C v (x j)) - ∑ e, w e)) ≤ 0 := by
  have hg : Quartic (edge R) := rotation_quartic hR (four_of_min_cut htri h3 (by decide))
  obtain ⟨k,hk,D,hd,hfreq⟩ :=
    exists_matching_cover R hR (four_of_min_cut htri h3 (by decide)) htri
  have hs := fun A B D' => line_edge_law hR htri h3 hsize hk hd hfreq
    0 (fun h => False.elim (h rfl)) (A := A) (B := B) (C := D')
  rw [corner_uniform] at hs
  obtain ⟨A,B,F,X,H,hm,hx,hr,hc,hav⟩ := price_rows hg hC
    (e := incidence R none) (fun A B D h => (hs A B D h).paid hg hw)
  have hcst := hav _ ((hs A B F hm).paid hg hw)
  refine ⟨fun j => X j.succ,fun j => H j.succ,fun j => hx _,fun j => hr _,fun j => hc _,?_⟩
  rw [Fin.sum_univ_succ] at hcst
  have hn (j : Fin 3) : (0 : Fin 4) ≠ j.succ := Ne.symm j.succ_ne_zero
  simp only [omitState,hn,Fin.succ_ne_zero,↓reduceIte,zero_mul,zero_add,← mul_sum] at hcst
  linarith only [hcst]

include hR htri h3 hsize in
/-- The two price inequalities allow arbitrary choices of the pairs at the children. -/
theorem line_prices_of_cover {k : ℕ} {D : Fin (3*k) → Finset (Option V)}
    (hk : 0 < k) (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (hsep : ∀ i, i ≠ none → ∀ j, none ∉ D j → i ∉ D j → separate R (D j) none i) :
    OpenPrices (edge R) := by
  have hg : Quartic (edge R) := rotation_quartic hR (four_of_min_cut htri h3 (by decide))
  apply prices_at_ports hg (e := incidence R none) (line_order hR htri none)
  intro A B C hm
  exact corner_tests fun s => line_edge_law hR htri h3 hsize hk hd hfreq s (fun _ => hsep) hm

include hR htri h3 hsize in
theorem line_prices (hspace : Spaced R none) : OpenPrices (edge R) := by
  obtain ⟨k,hk,D,hd,hfreq⟩ :=
    exists_matching_cover R hR (four_of_min_cut htri h3 (by decide)) htri
  exact line_prices_of_cover hR htri h3 hsize hk hd hfreq
    (fun i hi j hr hiD => hspace.sep (hd j) hi hr hiD)

#print axioms line_edge_law
#print axioms line_split_prices
#print axioms line_prices_of_cover
#print axioms line_prices
end
end CutParityLaw.Triangles
