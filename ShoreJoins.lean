import ShoreCorrection
import TripleParityJoin
import AverageRepair

/-!
# Connected joins with prescribed parities inside a shore

The parity requirement can specify any even set of interior vertices.
A prescribed edge connects both colors after root deletion.
Give this edge to the first color and a copy to the second color.
-/

namespace RailBridge.Paired
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : E → Option V × Option V} {v : V}

private theorem join_first_color (hsize : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hr : intersectionCount g % 4 = 2)
    (hv : (star g (some v) ∩ star g none).card = 1)
    {e : E} (he : e ∉ star g none) (hev : e ∈ star g (some v))
    (L : (V → 𝔽) → 𝔽) (ha : ∀ f h, L (f+h) = L f + L h) (hc : L (fun _ => 1) = 0) :
    let D := univ \ star g none
    ∃ A ⊆ D, Away g none A ∧ Away g none ((D \ A) ∪ {e}) ∧
      ∀ f : Option V → 𝔽, (∑ i ∈ A, (f (g i).1 + f (g i).2)) = L (f ∘ some) := by
  intro D
  obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < (star g (some v) ∩ star g none).card by omega)
  obtain ⟨hav,har⟩ := mem_inter.mp ha'
  obtain ⟨R,hR⟩ := subset_parity_exists (interior g v)
    (fun f hf => interior_connected hg v f fun i _ => hf i) L ha hc
  let t (i : E) : 𝔽 := if i ∈ R ∧ i ∈ D then 1 else 0
  have ht : t a = 0 := by simp [t,D,har]
  obtain ⟨x,hx,hconn⟩ := one_repair_shift hsize hg hl hr he hev hev hav
    (fun h => he (h.symm ▸ har)) true t
  let z (i) := decide ((x.val + t) i = 1)
  let A := D.filter fun i => z i = true
  have hz : z e = true := by
    change (z e ^^ z a) = true at hx
    have hza : z a = false := by simp [z,x.property.2 a har,ht]
    simpa [hza] using hx
  have hd {i} (h₁ : (g i).1 ≠ none) (h₂ : (g i).2 ≠ none) : i ∈ D := by
    simp [D,star,h₁,h₂]
  refine ⟨A,filter_subset _ _,?_,?_,?_⟩
  · intro f hf
    apply hconn true f
    intro i hi h₁ h₂
    have hi' : z i = true ∨ i = e := by simpa [color,z] using hi
    exact hf i (mem_filter.mpr ⟨hd h₁ h₂,hi'.elim id (fun h => h.symm ▸ hz)⟩) h₁ h₂
  · intro f hf
    apply hconn false f
    intro i hi h₁ h₂
    have hi' : z i = false ∨ i = e := by simpa [color,z] using hi
    apply hf i _ h₁ h₂
    rcases hi' with h|h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hd h₁ h₂,by simp [A,h]⟩)
    exact mem_union_right _ (mem_singleton.mpr h)
  intro f
  let b (i) := f (g i).1 + f (g i).2
  have hdot : (∑ i ∈ D, x.val i * b i) = 0 := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) ?_
    · intro i _ hi
      have hn : i ∈ star g none := by simpa [D] using hi
      simp [x.property.2 i hn]
    simpa only [b,Binary.diff,show ∀ a b : 𝔽, a - b = a + b by decide] using x.property.1 f
  have hs : (∑ i ∈ D, t i * b i) = L (f ∘ some) := by
    rw [← hR (f ∘ some)]
    refine Eq.trans (sum_subset (subset_univ _) (f := fun i => t i * b i)
      (by intro i _ hi; simp [t,hi])) ?_
    rw [show R = univ.filter (fun i => i ∈ R) by ext; simp, sum_filter]
    apply sum_congr rfl
    intro i _
    rcases h : g i with ⟨_|u,_|w⟩ <;> simp [t,b,D,star,h,interior] <;>
      split <;> simp [show ∀ a : 𝔽, a + a = 0 by decide]
  have hpt (i) : (if z i = true then b i else 0) = (x.val i + t i) * b i := by
    exact (by decide : ∀ a b : 𝔽, (if decide (a = 1) = true then b else 0) = a * b) _ _
  change (∑ i ∈ A, b i) = _
  rw [show A = D.filter (fun i => z i = true) from rfl,sum_filter]
  simp_rw [hpt,add_mul]
  rw [sum_add_distrib,hdot,zero_add,hs]

/-- Divide the interior edges and the correction into two connected joins.
Both have the same prescribed degree parities. Both can use the same endpoint pair. -/
theorem split_corrected_shore (hsize : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hr : intersectionCount g % 4 = 2)
    (hv : (star g (some v) ∩ star g none).card = 1)
    (L : (V → 𝔽) → 𝔽) (ha : ∀ f h, L (f+h) = L f + L h) (hc : L (fun _ => 1) = 0)
    {J : Type} [Fintype J] {d : J → Option V × Option V}
    (hd : ∀ j, ∃ e ∈ univ \ star g none, d j = g e ∨ d j = (g e).swap)
    (hp : ∀ f : Option V → 𝔽, (∑ j, (f (d j).1 + f (d j).2)) =
      ∑ e ∈ univ \ star g none, (f (g e).1 + f (g e).2)) :
    let D := univ \ star g none
    ∃ (K : Bool → Type) (_ : ∀ i, Fintype (K i)) (a : ∀ i, K i → Option V × Option V),
      (∀ i j, ∃ e ∈ D, a i j = g e ∨ a i j = (g e).swap) ∧
      (∀ i, ∀ f : Option V → 𝔽,
        (∑ j, (f (a i j).1 + f (a i j).2)) = L (f ∘ some)) ∧
      (∀ i, ∀ f : Option V → Bool, (∀ j, f (a i j).1 = f (a i j).2) →
        ∀ u w, f (some u) = f (some w)) ∧
      ∀ c : Option V → Option V → ℝ, (∑ i, ∑ j, c (a i j).1 (a i j).2) =
        (∑ e ∈ D, c (g e).1 (g e).2) + ∑ j, c (d j).1 (d j).2 := by
  classical
  intro D
  obtain ⟨e,he,hev,j₀,hj⟩ := third_contact hg hv hd hp
  obtain ⟨A,hA,h₁,h₂,h₃⟩ := join_first_color hsize hg hl hr hv he hev L ha hc
  let K : Bool → Type := Bool.rec (motive := fun _ => Type) (↥(D \ A) ⊕ J) (↥A)
  let a : ∀ i, K i → Option V × Option V :=
    Bool.rec (motive := fun i => K i → Option V × Option V)
      (Sum.elim (fun i : ↥(D \ A) => g i.val) d) (fun i : ↥A => g i.val)
  let hK : ∀ i, Fintype (K i) :=
    Bool.rec (motive := fun i => Fintype (K i)) (inferInstanceAs (Fintype (↥(D \ A) ⊕ J)))
      (inferInstanceAs (Fintype (↥A)))
  refine ⟨K,hK,a,?_,?_,?_,?_⟩
  · rintro (_|_) j
    · change ↥(D \ A) ⊕ J at j
      rcases j with j|j
      · exact ⟨j.val,(mem_sdiff.mp j.property).1,Or.inl rfl⟩
      exact hd j
    change ↥A at j
    exact ⟨j.val,hA j.property,Or.inl rfl⟩
  · rintro (_|_) f
    · let b (e) := f (g e).1 + f (g e).2
      change (∑ j : ↥(D \ A) ⊕ J, (f (a false j).1 + f (a false j).2)) = _
      rw [Fintype.sum_sum_type]
      change (∑ j : ↥(D \ A), b j.val) + (∑ j, (f (d j).1 + f (d j).2)) = _
      rw [sum_coe_sort _ b,hp,← h₃]
      change (∑ i ∈ D \ A, b i) + (∑ i ∈ D, b i) = ∑ i ∈ A, b i
      rw [← sum_sdiff hA,← add_assoc,show ∀ t : 𝔽, t+t=0 by decide,zero_add]
    exact (sum_coe_sort A (fun i => f (g i).1 + f (g i).2)).trans (h₃ f)
  · rintro (_|_) f hf u w
    · apply h₂ f _ _ _ (by simp) (by simp)
      intro i hi _ _
      rcases mem_union.mp hi with hi|hi
      · exact hf (Sum.inl (⟨i,hi⟩ : ↥(D \ A)) : ↥(D \ A) ⊕ J)
      obtain rfl := mem_singleton.mp hi
      have hj' : f (d j₀).1 = f (d j₀).2 := hf (Sum.inr j₀ : ↥(D \ A) ⊕ J)
      rcases hj with h|h
      · rwa [h] at hj'
      rw [h] at hj'
      exact hj'.symm
    exact h₁ f (fun i hi _ _ => hf (⟨i,hi⟩ : ↥A)) _ _ (by simp) (by simp)
  · intro c
    let b (e) := c (g e).1 (g e).2
    rw [Fintype.sum_bool]
    change (∑ j : ↥A, b j.val) + (∑ j : ↥(D \ A) ⊕ J, c (a false j).1 (a false j).2) = _
    rw [Fintype.sum_sum_type]
    change (∑ j : ↥A, b j.val) + ((∑ j : ↥(D \ A), b j.val) +
      ∑ j, c (d j).1 (d j).2) = _
    rw [sum_coe_sort A b,sum_coe_sort _ b,← add_assoc,add_comm (∑ i ∈ A, b i),sum_sdiff hA]

#print axioms split_corrected_shore

/-- For each prescribed even set of odd vertices, one law gives connected joins.
Each interior pair has mean multiplicity two thirds of its original multiplicity. -/
theorem connected_join_law (hsize : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hr : intersectionCount g % 4 = 2)
    (L : (V → 𝔽) → 𝔽) (ha : ∀ f h, L (f+h) = L f + L h) (hc : L (fun _ => 1) = 0) :
    let D := univ \ star g none
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (K : I → Type) (_ : ∀ i, Fintype (K i))
      (a : ∀ i, K i → Option V × Option V),
      (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i j, ∃ e ∈ D, a i j = g e ∨ a i j = (g e).swap) ∧
      (∀ i, ∀ f : Option V → 𝔽,
        (∑ j, (f (a i j).1 + f (a i j).2)) = L (f ∘ some)) ∧
      (∀ i, ∀ f : Option V → Bool, (∀ j, f (a i j).1 = f (a i j).2) →
        ∀ u w, f (some u) = f (some w)) ∧
      ∀ c : Option V → Option V → ℝ, (∀ u w, c u w = c w u) → (∀ u, c u u = 0) →
        (∑ i, p i * ∑ j, c (a i j).1 (a i j).2) = 2/3 * ∑ e ∈ D, c (g e).1 (g e).2 := by
  intro D
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (star g none).card by rw [hg.degree]; decide)
  obtain ⟨v,hv⟩ : ∃ v : V, b ∈ star g (some v) := by
    rcases h : g b with ⟨_|a,_|a'⟩ <;> simp [star,h] at hb
    · exact ⟨a',by simp [star,h]⟩
    exact ⟨a,by simp [star,h]⟩
  have hsingle := le_antisymm (distinct_contacts hsize hg hl hr v)
    (card_pos.mpr ⟨b,mem_inter.mpr ⟨hv,hb⟩⟩)
  obtain ⟨I,_,p,J,hJ,d,hp,hm,hd,hpar,hcost⟩ := third_correction hg hl
  choose K hK a hu hb hj he using fun i =>
    split_corrected_shore hsize hg hl hr hsingle L ha hc (hd i) (hpar i)
  refine ⟨I × Bool,inferInstance,fun x => p x.1 / 2,fun x => K x.1 x.2,
    fun x => hK x.1 x.2,fun x => a x.1 x.2,fun x => half_pos (hp _),?_,
    fun x => hu x.1 x.2,fun x => hb x.1 x.2,fun x => hj x.1 x.2,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,add_halves,hm]
  intro c cs cz
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,he,div_mul_eq_mul_div,mul_add,← sum_div,sum_add_distrib,
    ← sum_mul,hm,one_mul,hcost c cs cz]
  ring

#print axioms connected_join_law

end
end RailBridge.Paired
