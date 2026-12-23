import UniformRank.Moments
import UniformPrices

/-! The root state and each other star state have a uniform joint law. -/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

private def stateChar (s : Fin 4) (j : Fin 3) : ℝ :=
  shade (pattern s 0) * shade (pattern s j.succ)

private def edgeChar (x : Fin 4 → Bool) (j : Fin 3) : ℝ :=
  shade (x 0) * shade (x j.succ)

private def stateKernel (s : Fin 4) (x : Fin 4 → Bool) : ℝ :=
  1 + ∑ j, stateChar s j * edgeChar x j

private theorem stateKernel_eq (s : Fin 4) (x : Fin 4 → Bool)
    (hx : Even (∑ i, (x i).toNat)) :
    stateKernel s x = if cutState x = s then 4 else 0 := by
  have key : ∀ a b c d : Bool, ∀ s : Fin 4,
      Even (a.toNat + b.toNat + c.toNat + d.toNat) →
      stateKernel s ![a, b, c, d] = if cutState ![a, b, c, d] = s then 4 else 0 := by
    intro a b c d s h
    fin_cases s <;> cases a <;> cases b <;> cases c <;> cases d <;>
      simp (disch := decide) [stateKernel, stateChar, edgeChar, pattern, cutState, shade,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] at h ⊢ <;>
      norm_num [even_iff_two_dvd] at h ⊢
  have hv : ![x 0, x 1, x 2, x 3] = x := by
    funext i
    fin_cases i <;> rfl
  rw [← hv]
  apply key
  simpa [Fin.sum_univ_four] using hx

private theorem state_value_kernel (z : Fin 4 → ℝ) (x : Fin 4 → Bool)
    (hx : Even (∑ i, (x i).toNat)) :
    ∑ s, z s * stateKernel s x = 4 * z (cutState x) := by
  simp_rw [stateKernel_eq _ x hx]
  simp
  ring

private theorem no_two_common (h4 : 4 ≤ Fintype.card (Option V))
    (hg : Quartic g) (hc : SixCuts g) {u v : Option V} (huv : u ≠ v)
    {a b : E} (hab : a ≠ b)
    (hau : a ∈ star g u) (hbu : b ∈ star g u)
    (hav : a ∈ star g v) (hbv : b ∈ star g v) : False := by
  have hsub : ({a, b} : Finset E) ⊆ star g u ∩ star g v := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp_all
  have hcard := card_le_card hsub
  have hsmall := hc.simple hg h4 u v huv
  simp [hab] at hcard
  omega

private theorem cross_pair_zero (h4 : 4 ≤ Fintype.card (Option V))
    (hg : Quartic g) (hc : SixCuts g) {u v : Option V} (huv : u ≠ v)
    {a b c d : E} (hab : a ≠ b) (hcd : c ≠ d)
    (hau : a ∈ star g u) (hbu : b ∈ star g u)
    (hcv : c ∈ star g v) (hdv : d ∈ star g v) :
    ∑ i : EvenColors g,
      (shade (i.val a) * shade (i.val b)) * (shade (i.val c) * shade (i.val d)) = 0 := by
  by_cases hac : a = c
  · subst c
    have hbd : b ≠ d := fun h => no_two_common h4 hg hc huv hab hau hbu hcv (h ▸ hdv)
    have hz := pair_sum_zero hg hbd
    convert hz using 1
    apply sum_congr rfl
    intro i hi
    calc
      shade (i.val a) * shade (i.val b) * (shade (i.val a) * shade (i.val d)) =
          (shade (i.val a) * shade (i.val a)) * (shade (i.val b) * shade (i.val d)) := by ring
      _ = _ := by rw [shade_square, one_mul]
  by_cases had : a = d
  · subst d
    have hbc : b ≠ c := by
      intro h
      have hbv : b ∈ star g v := by rw [h]; exact hcv
      exact no_two_common h4 hg hc huv hab hau hbu hdv hbv
    have hz := pair_sum_zero hg hbc
    convert hz using 1
    apply sum_congr rfl
    intro i hi
    calc
      shade (i.val a) * shade (i.val b) * (shade (i.val c) * shade (i.val a)) =
          (shade (i.val a) * shade (i.val a)) * (shade (i.val b) * shade (i.val c)) := by ring
      _ = _ := by rw [shade_square, one_mul]
  by_cases hbc : b = c
  · subst c
    have had' : a ≠ d := by
      intro h
      have hav : a ∈ star g v := by rw [h]; exact hdv
      exact no_two_common h4 hg hc huv hab hau hbu hav hcv
    have hz := pair_sum_zero hg had'
    convert hz using 1
    apply sum_congr rfl
    intro i hi
    calc
      shade (i.val a) * shade (i.val b) * (shade (i.val b) * shade (i.val d)) =
          (shade (i.val b) * shade (i.val b)) * (shade (i.val a) * shade (i.val d)) := by ring
      _ = _ := by rw [shade_square, one_mul]
  by_cases hbd : b = d
  · subst d
    have hac' : a ≠ c := by
      intro h
      have hav : a ∈ star g v := by rw [h]; exact hcv
      exact no_two_common h4 hg hc huv hab hau hbu hav hdv
    have hz := pair_sum_zero hg hac'
    convert hz using 1
    apply sum_congr rfl
    intro i hi
    calc
      shade (i.val a) * shade (i.val b) * (shade (i.val c) * shade (i.val b)) =
          (shade (i.val b) * shade (i.val b)) * (shade (i.val a) * shade (i.val c)) := by ring
      _ = _ := by rw [shade_square, one_mul]
  simpa only [mul_assoc] using four_sum_zero hg hc hab hac had hbc hbd hcd (by
    intro w hw
    have hwu : w = u := by
      by_contra hwu
      exact no_two_common h4 hg hc hwu hab hw.1 hw.2.1 hau hbu
    subst w
    exact no_two_common h4 hg hc huv hcd hw.2.2.1 hw.2.2.2 hcv hdv)

omit [Fintype V] in
private theorem star_bits_even {u : Option V} {p : Fin 4 → E}
    (hp : Function.Injective p) (hstar : univ.image p = star g u)
    (x : EvenColors g) : Even (∑ j, (x.val (p j)).toNat) := by
  have h := x.property u
  rw [← hstar] at h
  rw [sum_image (fun a _ b _ hab => hp hab)] at h
  simpa using h

private theorem kernel_sum (hg : Quartic g) {p : Fin 4 → E}
    (hp : Function.Injective p) (s : Fin 4) :
    ∑ x : EvenColors g, stateKernel s (x.val ∘ p) = Fintype.card (EvenColors g) := by
  simp only [stateKernel, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, one_mul]
  rw [show (∑ x : EvenColors g, ∑ j, stateChar s j * edgeChar (x.val ∘ p) j) = 0 by
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    rw [← mul_sum]
    have hpne : p 0 ≠ p j.succ := hp.ne (Fin.succ_ne_zero j).symm
    rw [show (∑ x : EvenColors g, edgeChar (x.val ∘ p) j) = 0 by
      simpa only [edgeChar, Function.comp_apply] using pair_sum_zero hg hpne,
      mul_zero]]
  norm_num

private theorem kernel_cross_sum (h4 : 4 ≤ Fintype.card (Option V))
    (hg : Quartic g) (hc : SixCuts g) {u v : Option V} (huv : u ≠ v)
    {p r : Fin 4 → E} (hp : Function.Injective p) (hr : Function.Injective r)
    (hpstar : univ.image p = star g u) (hrstar : univ.image r = star g v)
    (s t : Fin 4) :
    ∑ x : EvenColors g, stateKernel s (x.val ∘ p) * stateKernel t (x.val ∘ r) =
      Fintype.card (EvenColors g) := by
  simp only [stateKernel]
  rw [show (∑ x : EvenColors g,
      (1 + ∑ j, stateChar s j * edgeChar (x.val ∘ p) j) *
        (1 + ∑ k, stateChar t k * edgeChar (x.val ∘ r) k)) =
      ∑ x : EvenColors g, (1 +
        ∑ j, stateChar s j * edgeChar (x.val ∘ p) j +
        ∑ k, stateChar t k * edgeChar (x.val ∘ r) k +
        ∑ j, ∑ k, stateChar s j * stateChar t k *
          (edgeChar (x.val ∘ p) j * edgeChar (x.val ∘ r) k)) by
    apply sum_congr rfl
    intro x hx
    have hprod :
        (∑ j, stateChar s j * edgeChar (x.val ∘ p) j) *
          (∑ k, stateChar t k * edgeChar (x.val ∘ r) k) =
        ∑ j, ∑ k, stateChar s j * stateChar t k *
          (edgeChar (x.val ∘ p) j * edgeChar (x.val ∘ r) k) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      ring
    rw [← hprod]
    ring]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, one_mul]
  have hpairs : (∑ x : EvenColors g, ∑ j, stateChar s j * edgeChar (x.val ∘ p) j) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    rw [← mul_sum]
    have hne : p 0 ≠ p j.succ := hp.ne (Fin.succ_ne_zero j).symm
    rw [show (∑ x : EvenColors g, edgeChar (x.val ∘ p) j) = 0 by
      simpa only [edgeChar, Function.comp_apply] using pair_sum_zero hg hne,
      mul_zero]
  have hpairs' : (∑ x : EvenColors g, ∑ k, stateChar t k * edgeChar (x.val ∘ r) k) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro k hk
    rw [← mul_sum]
    have hne : r 0 ≠ r k.succ := hr.ne (Fin.succ_ne_zero k).symm
    rw [show (∑ x : EvenColors g, edgeChar (x.val ∘ r) k) = 0 by
      simpa only [edgeChar, Function.comp_apply] using pair_sum_zero hg hne,
      mul_zero]
  have hcross : (∑ x : EvenColors g, ∑ j, ∑ k,
      stateChar s j * stateChar t k *
        (edgeChar (x.val ∘ p) j * edgeChar (x.val ∘ r) k)) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    rw [sum_comm]
    apply sum_eq_zero
    intro k hk
    rw [← mul_sum]
    have hpne : p 0 ≠ p j.succ := hp.ne (Fin.succ_ne_zero j).symm
    have hrne : r 0 ≠ r k.succ := hr.ne (Fin.succ_ne_zero k).symm
    have hmemP (z : Fin 4) : p z ∈ star g u := by
      rw [← hpstar]
      exact mem_image_of_mem p (mem_univ z)
    have hmemR (z : Fin 4) : r z ∈ star g v := by
      rw [← hrstar]
      exact mem_image_of_mem r (mem_univ z)
    rw [show (∑ x : EvenColors g,
        edgeChar (x.val ∘ p) j * edgeChar (x.val ∘ r) k) = 0 by
      simpa only [edgeChar, Function.comp_apply] using cross_pair_zero h4 hg hc huv hpne hrne
        (hmemP 0) (hmemP j.succ) (hmemR 0) (hmemR k.succ),
      mul_zero]
  rw [hpairs, hpairs', hcross]
  norm_num

private theorem kernel_price_sum (h4 : 4 ≤ Fintype.card (Option V))
    (hg : Quartic g) (hc : SixCuts g) {u v : Option V} (huv : u ≠ v)
    {p r : Fin 4 → E} (hp : Function.Injective p) (hr : Function.Injective r)
    (hpstar : univ.image p = star g u) (hrstar : univ.image r = star g v)
    (s : Fin 4) (z : Fin 4 → ℝ) :
    ∑ x : EvenColors g,
      (1 / Fintype.card (EvenColors g) : ℝ) * stateKernel s (x.val ∘ p) *
        z (cutState (x.val ∘ r)) = (∑ t, z t) / 4 := by
  letI : Nonempty (EvenColors g) := ⟨⟨fun _ => false, by intro; simp⟩⟩
  have hcard : (Fintype.card (EvenColors g) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (EvenColors g) ≠ 0)
  have hvalue (x : EvenColors g) :
      z (cutState (x.val ∘ r)) = (1 / 4 : ℝ) * ∑ t, z t * stateKernel t (x.val ∘ r) := by
    have h := state_value_kernel z (x.val ∘ r) (star_bits_even hr hrstar x)
    linarith
  simp_rw [hvalue]
  rw [show (∑ x : EvenColors g,
      (1 / Fintype.card (EvenColors g) : ℝ) * stateKernel s (x.val ∘ p) *
        ((1 / 4 : ℝ) * ∑ t, z t * stateKernel t (x.val ∘ r))) =
      (1 / (4 * Fintype.card (EvenColors g)) : ℝ) *
        ∑ t, z t * ∑ x : EvenColors g,
          stateKernel s (x.val ∘ p) * stateKernel t (x.val ∘ r) by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    apply sum_congr rfl
    intro x hx
    ring]
  simp_rw [kernel_cross_sum h4 hg hc huv hp hr hpstar hrstar]
  rw [← sum_mul]
  field_simp
  ring

/-- Conditioning on one root state preserves interior signs and mean star prices. -/
theorem slice_sign_law (hg : Quartic g) (hc : SixCuts g)
    (h4 : 4 ≤ Fintype.card (Option V))
    (e : Fin 4 → E) (he : Function.Injective e)
    (hestar : univ.image e = star g none) (s : Fin 4) :
    let I := EvenColors g
    let q : I → ℝ := fun i =>
      if cutState (i.val ∘ e) = s then 4 / (Fintype.card I : ℝ) else 0
    (∑ i, q i = 1) ∧
    (∀ a d, a ≠ d → a ∉ star g none → d ∉ star g none →
      ∑ i, q i * (shade (i.val a) * shade (i.val d)) = 0) ∧
    ∀ (C : Option V → (E → Bool) → ℝ) (t : ℝ),
      C none = (fun _ => (0 : ℝ)) → StarPriceSum g C t →
      ∑ i, q i * ∑ v, C v i.val = t / 4 := by
  dsimp only
  letI : Nonempty (EvenColors g) := ⟨⟨fun _ => false, by intro; simp⟩⟩
  have hcard : (Fintype.card (EvenColors g) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (EvenColors g) ≠ 0)
  have hroot (i : EvenColors g) : Even (∑ j, ((i.val ∘ e) j).toNat) :=
    star_bits_even he hestar i
  have hq (i : EvenColors g) :
      (if cutState (i.val ∘ e) = s then
          4 / (Fintype.card (EvenColors g) : ℝ) else 0) =
        (1 / Fintype.card (EvenColors g) : ℝ) * stateKernel s (i.val ∘ e) := by
    rw [stateKernel_eq s _ (hroot i)]
    split_ifs <;> field_simp
  constructor
  · simp_rw [hq]
    rw [← mul_sum, kernel_sum hg he s]
    field_simp
  constructor
  · intro a d had ha hd
    have hweighted : ∑ i : EvenColors g,
        stateKernel s (i.val ∘ e) * (shade (i.val a) * shade (i.val d)) = 0 := by
      simp only [stateKernel, add_mul, sum_add_distrib]
      simp only [one_mul]
      rw [pair_sum_zero hg had]
      simp only [zero_add]
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_eq_zero
      intro j hj
      rw [show (∑ x : EvenColors g,
          stateChar s j * edgeChar (x.val ∘ e) j *
            (shade (x.val a) * shade (x.val d))) =
          stateChar s j * ∑ x : EvenColors g,
            edgeChar (x.val ∘ e) j * (shade (x.val a) * shade (x.val d)) by
        rw [mul_sum]
        apply sum_congr rfl
        intro x hx
        ring]
      have he0j : e 0 ≠ e j.succ := he.ne (Fin.succ_ne_zero j).symm
      have he0 : e 0 ∈ star g none := by
        rw [← hestar]
        exact mem_image_of_mem e (mem_univ 0)
      have hej : e j.succ ∈ star g none := by
        rw [← hestar]
        exact mem_image_of_mem e (mem_univ j.succ)
      have he0a : e 0 ≠ a := fun h => ha (h ▸ he0)
      have he0d : e 0 ≠ d := fun h => hd (h ▸ he0)
      have heja : e j.succ ≠ a := fun h => ha (h ▸ hej)
      have hejd : e j.succ ≠ d := fun h => hd (h ▸ hej)
      rw [show (∑ i : EvenColors g,
          edgeChar (i.val ∘ e) j * (shade (i.val a) * shade (i.val d))) = 0 by
        simpa only [edgeChar, Function.comp_apply, mul_assoc] using
          four_sum_zero hg hc he0j he0a he0d heja hejd had (by
            intro v hv
            have hvn : v = none := by
              by_contra hvn
              exact no_two_common h4 hg hc hvn he0j hv.1 hv.2.1 he0 hej
            subst v
            exact ha hv.2.2.1),
        mul_zero]
    simp_rw [hq]
    rw [show (∑ i : EvenColors g,
        (1 / Fintype.card (EvenColors g) : ℝ) * stateKernel s (i.val ∘ e) *
          (shade (i.val a) * shade (i.val d))) =
        (1 / Fintype.card (EvenColors g) : ℝ) *
          (∑ i : EvenColors g,
            stateKernel s (i.val ∘ e) * (shade (i.val a) * shade (i.val d))) by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      ring,
      hweighted, mul_zero]
  · intro C t h0 ht
    obtain ⟨p, z, hp, ht⟩ := ht
    have hoption (i : EvenColors g) :
        (∑ v : Option V, C v i.val) = ∑ v : V, C (some v) i.val := by
      rw [Fintype.sum_option, h0]
      simp
    simp_rw [hoption]
    simp only [mul_sum]
    rw [sum_comm]
    have hslice (v : V) :
        ∑ i : EvenColors g,
          (if cutState (i.val ∘ e) = s then
              4 / (Fintype.card (EvenColors g) : ℝ) else 0) * C (some v) i.val =
            (∑ j, z v j) / 4 := by
      simp_rw [hq, (hp v).2.2]
      exact kernel_price_sum h4 hg hc (fun h => Option.some_ne_none v h.symm) he (hp v).1
        hestar (hp v).2.1 s (z v)
    simp_rw [hslice]
    rw [← sum_div]
    rw [ht]

#print axioms slice_sign_law

end
end RailBridge.Paired
