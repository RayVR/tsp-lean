import BypassRepair
import ForkSwitch
import RootMass

/-!
# State and edge prices at two adjacent vertices

Use separate upper bounds when the three path edges have one color
and when the middle edge has the other color. Their weighted mean
gives an admissible price correction at the new vertex.
-/

namespace RailBridge.Paired.Bypass
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {t v : V} {e p q : E} {i j : Rest v}
    {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ} {C : V → (E → Bool) → ℝ} {δ : ℝ}
    (h : Bypass g t v e p q i j) {u : Rest v} (hu : u.val ≠ t)

include h

private theorem total_charge {L : (E → Bool) → ℝ}
    {x y : E → Bool} {M : ℝ} (hl : C t x + C v x ≤ L y + M)
    (hx : ∀ d, d ≠ e → x d = y (port p q d)) (hc : ∀ a, StarPrice (star g a) (C a)) :
    let D (a : Rest v) := if a.val = t then L else fun b => C a.val (b ∘ port p q)
    (∑ a, C a x) ≤ (∑ a, D a y) + M := by
  intro D
  have hs (a : Rest v) : C a.val x + (if a.val = t then C v x else 0) ≤
      D a y + if a.val = t then M else 0 := by
    by_cases ha : a.val = t
    · simpa [D,ha] using hl
    simp only [D,if_neg ha,add_zero]
    exact ((hc _).congr (fun d hd => hx d (fun he => h.remote a ha (he ▸ hd)))).le
  have he (a : Rest v) : a.val = t ↔ a = ⟨t,h.tv⟩ := by simp [Subtype.ext_iff]
  rw [rest_sum v (fun a => C a x)]
  simpa only [he,sum_add_distrib,sum_ite_eq',mem_univ,if_true] using
    sum_le_sum (s := univ) (fun a _ => hs a)

include hu

/-- Join the middle vertices of the path and keep the shortcut as
one edge. This bound applies to arbitrary prices before removal. -/
theorem price_gap {n : ℕ} (ih : AtomicPrices n) (h4 : 4 ≤ Fintype.card V)
    (hn : Fintype.card V ≤ n + 1) (hg : Quartic g) (h6 : SixCuts g)
    (hf : TestFloor g u.val r s w (fun y => ∑ a, C a y) δ)
    (hr : Function.Injective r) (hi : univ.image r = star g u.val)
    (hc : ∀ a, StarPrice (star g a) (C a)) (h0 : C u.val = fun _ => 0)
    {A B : ℝ} (hab : ∀ x, Parity g x → x p = x q →
      C t x + C v x ≤ if x e = x p then A else B) :
    δ + min (w p) (w q) ≤ 5 * w e + (A + 2*B)/3 := by
  let W := price e p q w
  let M := (A + 2*B)/3
  obtain ⟨a,b,hnab,hs⟩ := card_eq_two.mp (h.sides hg).1
  let L (y : E → Bool) := (if y a = y b then A else B) - M
  let D (z : Rest v) := if z.val = t then L else fun y => C z.val (y ∘ port p q)
  have hcard : Fintype.card (Rest v) = Fintype.card V - 1 := by simp [Rest]
  haveI : Nontrivial (Rest v) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hsmall := h.quartic hg h6
  have hD (z) : StarPrice (star h.graph z) (D z) := by
    by_cases hz : z.val = t
    · have he : z = ⟨t,h.tv⟩ := Subtype.ext hz
      have hs' : {a,b} ⊆ star h.graph z := by rw [he,h.at_middle,hs]; exact subset_union_left
      rw [show D z = L from if_pos hz]
      exact StarPrice.two_values hsmall (hs' (by simp)) (hs' (by simp)) hnab A B
    rw [← h.port_star _ hz]
    simp only [D,if_neg hz]
    exact (hc _).transport (h.port_inj _ hz)
  have hD₀ : D u = fun _ => 0 := by simp [D,hu,h0]
  have hW (d) : 0 ≤ W d := by
    unfold W price
    split_ifs
    · exact le_max_of_le_left (hf.nonneg _)
    · exact le_rfl
    exact hf.nonneg _
  have hrep := prices_of_atoms ih (by omega : Fintype.card (Rest v) ≤ n) hsmall u W hW D hD hD₀
  have hp (k : Fin 4) : r k ∈ star g u.val := hi ▸ mem_image_of_mem r (mem_univ k)
  have hr' : Function.Injective (port p q ∘ r) := fun k l hkl =>
    hr (h.port_inj u hu (hp k) (hp l) hkl)
  have hi' : univ.image (port p q ∘ r) = star h.graph u := by
    rw [← image_image,hi,h.port_star u hu]
  obtain ⟨k,y,H,⟨hk,hy,ha,ht⟩,hcost⟩ := test_of_reply hr' hi' hrep s
  choose x hx hxp hxq hx' he using fun l => h.lift (hy l)
  choose T hT hw using fun l => h.repair hu hf.nonneg (ha l) (hx' l)
  have hroot (l) : x l ∘ r = y l ∘ (port p q ∘ r) :=
    funext fun z => hx' l (r z) (fun h' => h.remote u hu (h' ▸ hp z))
  have hb := hf.lower k x T ⟨hk,hx,hT,fun l => by rw [hroot]; exact ht l⟩
  have hcharge (l) : (∑ z, C z (x l)) ≤ (∑ z, D z (y l)) + M := by
    refine h.total_charge (L := L) ?_ (hx' l) hc
    have hne := he l
    rw [hs,sum_pair hnab] at hne
    have hs'' : x l e = x l p ↔ y l a = y l b :=
      hne.trans ((show ∀ a b : Bool, Even (a.toNat + b.toNat) ↔ a = b by decide) _ _)
    have hh := hab (x l) (hx l) ((hxp l).trans (hxq l).symm)
    simp only [hs''] at hh
    simpa only [L,sub_add_cancel] using hh
  have hs'' (l) : 6 * (∑ d ∈ T l, w d) + (∑ z, C z (x l)) ≤
      rowExcess W D (y l) (H l) + ((∑ d, W d) + 6*w e + M) := by
    unfold rowExcess W
    linarith only [hw l,hcharge l]
  have hsum := sum_le_sum (s := univ) fun l _ => hs'' l
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum hb
  unfold W M at hsum
  unfold W at hcost
  linarith only [hb,hsum,hcost,h.total w]

#print axioms price_gap

end
end RailBridge.Paired.Bypass
