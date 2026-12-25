import CoverLoss
import OmissionBill

/-!
# One price level for a mixture of alternatives

Each group can change its edge frequencies, matchings and omissions.
At a common level every choice of reference colors and valid credits
must give a bound above the mean allowance for this mixture.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V W E I J : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Nonempty W] [Fintype I] [Fintype J]
    {g : E → V × V} {G : E → W × W} {u : V} {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ}
    {c : (E → Bool) → ℝ} {ρ : ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}
    {a : J → ℝ}

section
variable {T : J → Type} [∀ j, Fintype (T j)] {q : ∀ j, T j → ℝ} {y : ∀ j, T j → E → Bool}

/-- One level bounds the weighted sum of the deficits. The mean
charge bound can differ between the groups of rows. -/
theorem BalancedTest.mixed_rank (h : BalancedTest g u r s w c ρ p x H)
    (hall : Connected G univ) (hg : ∀ S, Connected G S ↔ Away g u S)
    (ha : a ∈ stdSimplex ℝ J) (hq : ∀ j, q j ∈ stdSimplex ℝ (T j))
    (he : ∀ j i, Parity g (y j i))
    (hr : ∀ j, RootMass s (q j) (fun i => cutState (y j i ∘ r)))
    {B : J → ℝ} (hb : ∀ j, (∑ i, q j i * c (y j i)) ≤ B j) :
    ∃ (l : ℝ) (P : Finset E), 0 ≤ l ∧ (∀ e, e ∈ P ↔ l < w e) ∧ P.Nonempty ∧
      (6 * ρ - ∑ j, a j * B j) * P.card ≤
        6 * ∑ j, a j * ∑ i, q j i * ∑ b, (repairRank G (color (y j i) b) P : ℝ) := by
  let z (i : Sigma T) := a i.1 * q i.1 i.2
  let Y (i : Sigma T) := y i.1 i.2
  have hz : z ∈ stdSimplex ℝ (Sigma T) := by
    refine ⟨fun i => mul_nonneg (ha.1 _) ((hq _).1 _),?_⟩
    rw [Fintype.sum_sigma]
    simpa only [z,← mul_sum,(hq _).2,mul_one] using ha.2
  have hz' : RootMass s z (fun i => cutState (Y i ∘ r)) := by
    refine ⟨fun i hi => ?_,fun k hk => ?_⟩
    · exact mul_eq_zero_of_right _ ((hr i.1).1 _ hi)
    rw [Fintype.sum_sigma]
    simp only [z,Y,← mul_ite_zero,← mul_sum,(hr _).2 k hk,← sum_mul,ha.2,one_mul]
  obtain ⟨l,P,hl,hP,hn,hlo⟩ := h.alternative_rank hall hg hz (fun i => he i.1 i.2) hz'
  refine ⟨l,P,hl,hP,hn,?_⟩
  have hc : (∑ j, a j * ∑ i, q j i * c (y j i)) ≤ ∑ j, a j * B j :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j) (ha.1 j)
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at hlo
  simp only [z,Y,mul_assoc,← mul_sum] at hlo
  linarith only [hlo,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) P.card)]

/-- Choose a reference coloring and signed credits for each group
after selection of the level. Only transfers in one direction need
a check. A subset can count only if all its edges can change together. -/
theorem BalancedTest.mixed_cover (h : BalancedTest g u r s w c ρ p x H)
    (hall : Connected G univ) (hg : ∀ S, Connected G S ↔ Away g u S)
    (ha : a ∈ stdSimplex ℝ J) (hq : ∀ j, q j ∈ stdSimplex ℝ (T j))
    (he : ∀ j i, Parity g (y j i))
    (hr : ∀ j, RootMass s (q j) (fun i => cutState (y j i ∘ r)))
    {B : J → ℝ} (hb : ∀ j, (∑ i, q j i * c (y j i)) ≤ B j) :
    ∃ (l : ℝ) (P : Finset E), 0 ≤ l ∧ (∀ e, e ∈ P ↔ l < w e) ∧ P.Nonempty ∧
      ∀ Γ : J → ((E → Bool) → ℝ) → ℝ,
      (∀ j f, (∀ z, 0 ≤ f z) → Γ j f ≤ ∑ i, q j i * f (y j i)) →
      ∀ (t : J → E → Bool) (v : J → E → ℝ),
        let k (A : Finset E) := (repairRank G A P : ℝ)
        let L (j : J) := ∑ b, k (color (t j) b)
        let F (j : J) (b : Bool) (S : Finset E) :=
          k (color (t j) b \ S) + k (color (t j) (!b) ∪ S)
        (∀ j b S, S ⊆ P ∩ color (t j) b → S.Nonempty →
          (∃ i, 0 < q j i ∧ S ⊆ color (y j i) (!b)) →
          (∀ R ⊂ S, R.Nonempty → F j b R + F j b (S \ R) < F j b S + L j) →
          F j b S + ∑ e ∈ S, v j e ≤ L j) →
        (6 * ρ - ∑ j, a j * B j) * P.card ≤
          6 * ∑ j, a j * (L j - (∑ e ∈ P, v j e * ∑ i, q j i * diff (t j e) (y j i e)) -
            Γ j (fun z => max 0 (L j - (∑ b, k (color z b)) -
              ∑ e ∈ P, v j e * diff (t j e) (z e)))) := by
  obtain ⟨l,P,hl,hP,hn,hlo⟩ := h.mixed_rank hall hg ha hq he hr hb
  refine ⟨l,P,hl,hP,hn,fun Γ hpin t v => ?_⟩
  intro k L F hv
  refine hlo.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (le_sub_iff_add_le.mpr ?_))
      (ha.1 j)) (by norm_num))
  rw [add_right_comm]
  exact transfer_cover hall P (hq j) (y j) (hpin j) (t j) (v j) (hv j)

end

variable [Fintype V] {C : V → (E → Bool) → ℝ} {γ : ℝ} {d f : E}
    {D : J → Finset E} {m : J → V → Fin 3} {M : J → V → Finset E}

/-- Select a mixture of omission sets. One level tests the whole
mixture. Each group needs only a cover of sets with at most one
physical edge on each residual cut of size three. The cost bound
decreases by the unused amount on each prescribed row. -/
theorem BalancedTest.mixed_omissions
    (h : BalancedTest g u r s w (fun y => (∑ v, C v y) + γ * (2 - 3 * diff (y d) (y f))) ρ p x H)
    (P : PairCharges g u C) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (ha : a ∈ stdSimplex ℝ J)
    (hm : ∀ j v, Disjoint (star g v) (D j) → ∀ i, i ≠ m j v → P.a v i ≤ 0)
    (hm₀ : ∀ j, s ≠ 0 → M j u = {r 0,r s})
    (hm₁ : ∀ j v, v ≠ u → M j v = {P.d v 0,P.d v (m j v).succ})
    (hM : ∀ j v, M j v ⊆ star g v ∧ (M j v).card = 2)
    (hd₀ : ∀ j, (star g u ∩ D j).card = (if s = 0 then 1 else 0) ∨
      (s ≠ 0 ∧ (star g u ∩ D j).card = 2 ∧ r 0 ∉ D j))
    {n r' : J → ℕ} {Y : ∀ j, Fin (n j) → Finset (E ⊕ V)}
    (hY : ∀ j i, EvenState (manySplit g id (M j)) (Y j i))
    (hD : ∀ j i, Disjoint (Y j i) ((D j).image Sum.inl)) (hn : ∀ j, 0 < n j+r' j)
    (hc : ∀ j U, Odd (border (manySplit g id (M j)) U \ (D j).image Sum.inl).card →
      2*n j+3*r' j ≤ (border (manySplit g id (M j)) U \ (D j).image Sum.inl).card * r' j +
        ∑ i, (Y j i ∩ border (manySplit g id (M j)) U).card)
    (hab : ∀ j, γ = 0 ∨ (d ∈ D j ∧ f ∉ D j) ∨ (d ∉ D j ∧ f ∈ D j)) (o : Rest u) :
    let L := interior (rootGraph u g) o
    let B (j : J) := ∑ v, ∑ i : Fin 3,
      if {P.d v 0,P.d v i.succ} ⊆ D j ∨ star g v \ {P.d v 0,P.d v i.succ} ⊆ D j
        then 2 * P.a v i else 0
    let A (j : J) (U) := border (manySplit g id (M j)) U \ (D j).image Sum.inl
    let z (j : J) (i : Fin (n j)) (e : E) := decide (Sum.inl e ∈ Y j i)
    let N (j : J) := 3*((n j : ℝ) + r' j)
    ∃ (l : ℝ) (Q : Finset E), 0 ≤ l ∧ (∀ e, e ∈ Q ↔ l < w e) ∧ Q.Nonempty ∧
      let k (S : Finset E) := (repairRank L S Q : ℝ)
      let F (j : J) (S : Finset E) := k ((D j)ᶜ \ S) + k (D j ∪ S)
      let W (j : J) (i : Fin (n j)) := (Q \ D j) ∩ color (z j i) true
      let Z (j : J) (i : Fin (n j)) := (Q \ D j) \ W j i
      let U (j : J) (i : Fin (n j)) :=
        (Q \ D j).filter fun e => i.val < (univ.filter fun b => e ∈ W j b).card
      let R (j : J) := ∑ i, (F j ∅ + k ∅ - F j (U j i) - F j (Z j i))
      (6 * ρ - ∑ j, a j * B j) * Q.card ≤
        6 * ∑ j, a j * (k ∅ / 3 + 2 * F j ∅ / 3 - R j / N j) ∧
      ∀ (v : J → E → ℝ),
        (∀ j S, S ⊆ Q \ D j → S.Nonempty →
          (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → ∀ U, (A j U).card = 3 →
            Sum.inl e ∈ A j U → Sum.inl e' ∉ A j U) →
          (∀ R ⊂ S, R.Nonempty → F j R + F j (S \ R) < F j S + F j ∅) →
          F j S + ∑ e ∈ S, v j e ≤ F j ∅) →
        (6 * ρ - ∑ j, a j * B j) * Q.card ≤
          6 * ∑ j, a j * (F j ∅ - (∑ e ∈ Q \ D j, v j e) / 3 -
            (∑ i, max 0 (F j ∅ - F j (Z j i) - ∑ e ∈ Z j i, v j e)) / N j) := by
  classical
  intro L B A z N
  letI : Nonempty (Rest u) := ⟨o⟩
  have hall : Connected L univ := interior_connected (root_quartic u hg) o
  have haway (S) : Connected L S ↔ Away g u S :=
    Iff.trans ⟨away_of_interior,fun h' => h'.interior o⟩ rootGraph_away
  choose T hT q y hq he hroot hz hf htri hpin hv using fun j =>
    P.reserve_law hg hl hr hi (hm j) (hm₀ j) (hm₁ j) (hM j) (hd₀ j)
      (hY j) (hD j) (hn j) (hc j)
  letI : ∀ j, Fintype (T j) := hT
  have hprice (j) : (∑ i, q j i * ((∑ v, C v (y j i)) +
      γ * (2 - 3 * diff (y j i d) (y j i f)))) ≤ B j :=
    P.omission_mean (hq j) (hz j) (hf j) (hv j) (hab j)
  obtain ⟨l,Q,h₀,hQ,hn,ht⟩ := h.mixed_cover hall haway ha hq he hroot hprice
  let t (j : J) (e : E) := decide (e ∉ D j)
  have ht₀ (j) : color (t j) false = D j := by ext e; simp [t,color]
  have ht₁ (j) : color (t j) true = (D j)ᶜ := by ext e; simp [t,color]
  refine ⟨l,Q,h₀,hQ,hn,?_⟩
  intro k F W Z U R
  refine (and_iff_right_of_imp ?_).mpr ?_
  · intro cover
    have hy (j i) : W j i ⊆ Q \ D j := inter_subset_left
    choose v hv hsum _ hslack using fun j => row_discount hall Q (D j) (hy j)
    apply (cover v (fun j S hs _ _ _ => hv j S hs)).trans_eq
    congr 1
    refine sum_congr rfl fun j _ => congrArg (a j * ·) ?_
    have hs : (∑ i, max 0 (F j ∅ - F j (Z j i) - ∑ e ∈ Z j i, v j e)) = R j := hslack j
    have h₁ : (∑ e ∈ Q \ D j, v j e) = F j ∅ - k ∅ := hsum j
    rw [hs,h₁]
    ring
  intro v hcredit
  have hz₀ (j i e) (hd : e ∈ D j) : z j i e = false :=
    decide_eq_false (disjoint_right.mp (hD j i) (mem_image_of_mem Sum.inl hd))
  have heq (j i) : (∑ e ∈ Q, v j e * diff (t j e) (z j i e)) = ∑ e ∈ Z j i, v j e := by
    have hu : Z j i = Q.filter fun e => t j e ≠ z j i e := by
      ext e
      by_cases hd : e ∈ D j
      · simp [Z,W,t,hd,hz₀ j i e hd]
      cases h' : z j i e <;> simp [Z,W,t,color,hd,h']
    rw [hu,sum_filter]
    simp [diff,ite_not,mul_ite]
  have hyz (j i) : k (color (z j i) true) + k (color (z j i) false) = F j (Z j i) := by
    have h₁ : color (z j i) true ∪ Qᶜ = (D j)ᶜ \ Z j i ∪ Qᶜ := by
      ext e
      by_cases hd : e ∈ D j
      · simp [color,hd,hz₀ j i e hd]
      by_cases hq' : e ∈ Q <;> simp [Z,W,color,hd,hq']
    have h₀' : color (z j i) false ∪ Qᶜ = D j ∪ Z j i ∪ Qᶜ := by
      ext e
      by_cases hd : e ∈ D j
      · simp [color,hd,hz₀ j i e hd]
      by_cases hq' : e ∈ Q <;> cases h' : z j i e <;> simp [Z,W,color,hd,hq',h']
    simp only [F,k,repairRank_eq_fee hall,h₁,h₀']
  have hw (j) : (∑ e ∈ Q, v j e * ∑ i, q j i * diff (t j e) (y j i e)) =
      (∑ e ∈ Q \ D j, v j e) / 3 := by
    rw [sdiff_eq_filter,sum_div,sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hd : e ∈ D j
    · simp [t,hd,hz j e hd,diff]
    have hflip (i) : q j i * diff (t j e) (y j i e) =
        q j i - if y j i e then q j i else 0 := by
      cases h' : y j i e <;> simp [t,hd,h',diff]
    simp only [hflip,sum_sub_distrib,(hq j).2,hf j,if_neg hd]
    simp [hd]
    ring
  specialize ht (fun j f => (∑ i, f (z j i)) / N j) hpin t v
  simp only [Fintype.sum_bool,ht₀,ht₁,hw,heq] at ht
  dsimp only [k] at hyz
  simp only [hyz] at ht
  simp only [F,sdiff_empty,union_empty,k] at hcredit ⊢
  apply ht
  intro j b S hs hne hi' hi''
  obtain ⟨i,_,hy⟩ := hi'
  cases b
  · obtain ⟨e,he'⟩ := hne
    rw [ht₀] at hs
    have hd := (mem_inter.mp (hs he')).2
    have hh := hy he'
    simp [color,hz j e hd i] at hh
  rw [ht₁] at hs
  have hs' : S ⊆ Q \ D j := by simpa [sdiff_eq_inter_compl] using hs
  simp only [Bool.not_true,ht₀,ht₁] at hi'' ⊢
  apply hcredit j S hs' hne _ hi''
  intro e hed e' hed' hne' U hcard h₁ h₂
  have he₀ : y j i e = false := (mem_filter.mp (hy hed)).2
  have he₁ : y j i e' = false := (mem_filter.mp (hy hed')).2
  exact Bool.false_ne_true (he₁.symm.trans (htri j i e e' hne' ⟨U,hcard,h₁,h₂⟩ he₀))

#print axioms BalancedTest.mixed_omissions
#print axioms BalancedTest.mixed_rank
#print axioms BalancedTest.mixed_cover
end
end RailBridge.Paired
