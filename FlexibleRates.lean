import SelectiveLaw
import LowMatching

/-!
# A choice of edge frequencies on an arbitrary interior set

Cover all interior edges by matchings with probability one quarter.
Intersect each matching with the chosen set. On that intersection,
lower the frequency from two thirds to one third. The resulting
mean frequency on the chosen set is seven twelfths, except at the
single omission.
-/

namespace RailBridge.Paired
open Finset CycleMidpoint CyclePorts
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {r : Fin 4 → E} {f : E} {C : V → (E → Bool) → ℝ}

/-- In odd order, remove the root before the matching cover.
The preimage need only be a matching away from the root. -/
private theorem interior_cover (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (u : V) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (F : I → Finset E),
      (∀ i v, v ≠ u → (F i ∩ star g v).card ≤ 1) ∧
      ∀ d, 4 * (univ.filter fun i => d ∈ F i).card = Fintype.card I := by
  rcases Nat.even_or_odd (Fintype.card V) with he|ho
  · obtain ⟨I,hI,hi,F,hF,hfreq⟩ := quarter_cover hg hl he
    exact ⟨I,hI,hi,F,fun i v _ => (hF i v).le,hfreq⟩
  obtain ⟨p,hp,hi⟩ := number_star _ (hg.degree u)
  obtain ⟨a,ha⟩ := arms_of_simple (h6.simple hg hn) hp hi
  have he : Even (Fintype.card (Rest u)) := by
    rw [Nat.even_iff]
    simp only [Rest,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    have := Nat.odd_iff.mp ho
    omega
  obtain ⟨I,hI,hI',M,hM,hfreq⟩ := quarter_cover (ha.quartic hl hg h6) (ha.loopless hl) he
  let F (i) := univ.filter fun d => collapse g u p d ∈ M i
  refine ⟨I,hI,hI',F,fun i v hv => ?_,fun d => by simpa [F] using hfreq (collapse g u p d)⟩
  let w : Rest u := ⟨v,hv⟩
  rw [← card_image_of_injOn ((ha.local_inj hl w).mono
    (show (↑(F i ∩ star g v) : Set E) ⊆ ↑(star g w.val) from fun _ h => (mem_inter.mp h).2))]
  refine le_trans (card_le_card ?_) (hM i w).le
  rw [← ha.local_image hl w]
  intro d hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  exact mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp ha).1).2,
    mem_image_of_mem _ (mem_inter.mp ha).2⟩

/-- Mix laws for sets with zero or odd degrees. If each edge occurs
in one out of n sets, its frequency falls by one over three n. -/
theorem PairCharges.cover_rates (P : PairCharges g u C)
    (hm : ∀ v, ∃ m : Fin 3, ∀ j, j ≠ m → P.a v j ≤ 0)
    (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (s k : Fin 4) (hf : f ∉ star g u) :
    let d := if s = 0 then r k else f
    ∃ K : Finset E, K.card ≤ 2 ∧
      ∀ (I : Type) [Fintype I], 0 < Fintype.card I →
      ∀ (F : I → Finset E) (n : ℕ), 0 < n →
      (∀ a, n * (univ.filter fun i => a ∈ F i).card = Fintype.card I) →
      ∀ D : Finset E, Disjoint D K → Disjoint D (star g u) →
      (∀ i v, ((F i ∩ D).erase d ∩ star g v).card = 0 ∨
        Odd ((F i ∩ D).erase d ∩ star g v).card) →
        ∃ (J : Type) (_ : Fintype J) (q : J → ℝ) (y : J → E → Bool),
          q ∈ stdSimplex ℝ J ∧ (∀ j, Parity g (y j)) ∧
          RootMass s q (fun j => cutState (y j ∘ r)) ∧
          sep q y (r k) f = 2/3 ∧ (∀ v, (∑ j, q j * C v (y j)) ≤ 0) ∧
          ∀ a, (∑ j, if y j a then q j else 0) =
            if a = d then 0 else if a ∈ D then 2/3 - 1/(n : ℝ)/3 else 2/3 := by
  intro d
  obtain ⟨K,hK,hrow⟩ := P.selective_law hm hg hl h6 hn hr hi s k hf
  refine ⟨K,hK,fun I hI hpos F n hn' hfreq D hdk hdu hS => ?_⟩
  choose J hJ p x hp hx hroot hsep hcharge hrates using fun i =>
    hrow (F i ∩ D) (hdk.mono_left inter_subset_right) (hdu.mono_left inter_subset_right) (hS i)
  letI := hJ
  let a := (Fintype.card I : ℝ)⁻¹
  let q (t : Σ i, J i) := a * p t.1 t.2
  let y (t : Σ i, J i) := x t.1 t.2
  have ha : 0 < a := by unfold a; positivity
  have ha' : (Fintype.card I : ℝ) * a = 1 := mul_inv_cancel₀ (by positivity)
  have mean (F : (Σ i, J i) → ℝ) :
      (∑ t, q t * F t) = ∑ i, a * ∑ j, p i j * F ⟨i,j⟩ := by
    rw [Fintype.sum_sigma]
    simp only [q,mul_sum,mul_assoc]
  have indicator (A : (Σ i, J i) → Prop) [DecidablePred A] :
      (∑ t, if A t then q t else 0) =
        ∑ i, a * ∑ j, if A ⟨i,j⟩ then p i j else 0 := by
    rw [Fintype.sum_sigma]
    simp only [q,mul_sum,mul_ite,mul_zero]
  refine ⟨_,inferInstance,q,y,⟨fun t => mul_nonneg ha.le ((hp t.1).1 t.2),?_⟩,
    fun t => hx t.1 t.2,⟨fun t h => ?_,fun b hb => ?_⟩,?_,fun v => ?_,fun e => ?_⟩
  · rw [Fintype.sum_sigma]
    simp only [q,← mul_sum,fun i => (hp i).2,sum_const,card_univ,nsmul_eq_mul,mul_one]
    simpa [mul_comm] using ha'
  · exact mul_eq_zero_of_right _ ((hroot t.1).1 t.2 h)
  · rw [indicator]
    simp only [y,fun i => (hroot i).2 b hb,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,ha',
      one_mul]
  · unfold sep rate
    rw [mean]
    unfold sep rate at hsep
    simp only [y,hsep,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,ha',one_mul]
  · rw [mean]
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos ha.le (hcharge i v)
  rw [indicator]
  change (∑ i, a * ∑ j, if x i j e then p i j else 0) = _
  simp only [hrates,mem_inter]
  by_cases he : e = d
  · simp [d] at he
    simp [d,he]
  rw [if_neg he]
  by_cases hD : e ∈ D
  · have hq : (∑ i, if e ∈ F i then a else 0) = 1/(n : ℝ) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,eq_div_iff (by positivity)]
      have hc := congrArg (fun m : ℕ => (m : ℝ) * a) (hfreq e)
      simp only [ha',Nat.cast_mul] at hc
      linarith
    change e ≠ (if s = 0 then r k else f) at he
    simp only [if_neg he,hD,and_true,if_true]
    have heq (i) : a * (if e ∈ F i then 1/3 else 2/3) =
        a * (2/3) - (if e ∈ F i then a else 0)/3 := by split <;> ring
    simp only [heq,sum_sub_distrib,← sum_div,hq,sum_const,card_univ,nsmul_eq_mul,
      ← mul_assoc,ha']
    ring
  change e ≠ (if s = 0 then r k else f) at he
  simp only [if_neg he,hD,and_false,ite_false,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,ha',
    one_mul]

/-- The set of low frequencies can depend on the initial repair.
Only the omission and at most two high frequencies are fixed
outside the root. -/
theorem PairCharges.flexible_rates (P : PairCharges g u C)
    (hm : ∀ v, ∃ m : Fin 3, ∀ j, j ≠ m → P.a v j ≤ 0)
    (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (s k : Fin 4) (hf : f ∉ star g u) :
    let d := if s = 0 then r k else f
    ∃ K : Finset E, K.card ≤ 2 ∧
      ∀ D : Finset E, Disjoint D K → Disjoint D (star g u) →
        ∃ (J : Type) (_ : Fintype J) (q : J → ℝ) (y : J → E → Bool),
          q ∈ stdSimplex ℝ J ∧ (∀ j, Parity g (y j)) ∧
          RootMass s q (fun j => cutState (y j ∘ r)) ∧
          sep q y (r k) f = 2/3 ∧ (∀ v, (∑ j, q j * C v (y j)) ≤ 0) ∧
          ∀ a, (∑ j, if y j a then q j else 0) =
            if a = d then 0 else if a ∈ D then 7/12 else 2/3 := by
  intro d
  obtain ⟨K,hK,hrow⟩ := P.cover_rates hm hg hl h6 hn hr hi s k hf
  obtain ⟨I,hI,hpos,F,hF,hfreq⟩ := interior_cover hg hl h6 hn u
  refine ⟨K,hK,fun D hdk hdu => ?_⟩
  have hS (i v) : ((F i ∩ D) ∩ star g v).card ≤ 1 := by
    by_cases hv : v = u
    · rw [hv,disjoint_iff_inter_eq_empty.mp (hdu.mono_left inter_subset_right),card_empty]
      decide
    exact (card_le_card (inter_subset_inter_right inter_subset_left)).trans (hF i v hv)
  have hh (i v) : ((F i ∩ D).erase d ∩ star g v).card = 0 ∨
      Odd ((F i ∩ D).erase d ∩ star g v).card := by
    have : ((F i ∩ D).erase d ∩ star g v).card ≤ 1 :=
      (card_le_card (inter_subset_inter_right (erase_subset d _))).trans (hS i v)
    rw [Nat.odd_iff]
    omega
  simpa only [show (2:ℝ)/3 - 1/(↑(4:ℕ):ℝ)/3 = 7/12 by norm_num] using
    hrow I (Fintype.card_pos_iff.mpr hpos) F 4 (by decide) hfreq D hdk hdu hh

#print axioms PairCharges.flexible_rates
end
end RailBridge.Paired
