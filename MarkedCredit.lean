import ComparisonCredit
import SelectiveCredit
import FlexibleRates
import LevelFour
import CellExchange
import SwitchDistance

/-!
# One comparison and all ordinary vertex prices

A single distribution suffices against all initial rows.
Use a lower frequency off a minimum tree and two protected edges.
The mean of the four joint connection costs is strictly below
the initial repair cost. The same bound holds at every price level.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype J] {g : E → V × V} {u : V} {r : Fin 4 → E} {s k : Fin 4}
    {f : E} {C : V → (E → Bool) → ℝ} {w : E → ℝ} {c : (E → Bool) → ℝ}
    {ρ : ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}

private theorem mean_discount {q : J → ℝ} (hp : p ∈ stdSimplex ℝ I)
    (hq : q ∈ stdSimplex ℝ J) {a b : I → ℝ} {z : I → J → ℝ} {m : ℝ}
    (ha : (∑ i, p i * a i) = m) (hb : m/6 ≤ ∑ i, p i * b i)
    (h : ∀ i, 0 < p i → (2 - 3*(7/12:ℝ)) * b i ≤
      3 * ∑ j, q j * (a i - z i j)) :
    (∑ i, p i * ∑ j, q j * z i j) ≤ 71*m/72 := by
  have hh (i) : p i * b i ≤ 12 * (p i * a i - p i * ∑ j, q j * z i j) := by
    rcases (hp.1 i).eq_or_lt with hi|hi
    · simp [← hi]
    have ht := h i hi
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hq.2,one_mul] at ht
    linarith only [mul_le_mul_of_nonneg_left ht hi.le]
  have ht := sum_le_sum (s := univ) fun i _ => hh i
  rw [← mul_sum,sum_sub_distrib,ha] at ht
  linarith only [ht,hb]

/-- The root distribution can replace the root state of each
individual row. All ordinary charges are nonpositive in the mean.
Both cost bounds use independent samples from the two distributions. -/
theorem BalancedTest.marked_credit (h : BalancedTest g u r s w c ρ p x H)
    (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (o : Rest u)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (k : Fin 4) (hf : f ∉ star g u)
    (hC : TightStars g {u} C p x) (hu : C u = fun _ => 0) :
    let G := interior (rootGraph u g) o
    ∃ (J : Type) (_ : Fintype J) (q : J → ℝ) (y : J → E → Bool),
      q ∈ stdSimplex ℝ J ∧ (∀ j, Parity g (y j)) ∧
      RootMass s q (fun j => cutState (y j ∘ r)) ∧
      sep q y (r k) f = 2/3 ∧ (∀ v, (∑ j, q j * C v (y j)) ≤ 0) ∧
      (∑ i, p i * ∑ j, q j * ∑ b, ∑ a,
        fee G w (color (x i) a ∪ color (y j) b)) ≤ 71*ρ/72 ∧
      ∀ (t : ℝ) (P : Finset E), 0 ≤ t → (∀ a, a ∈ P ↔ t < w a) →
        (∑ i, p i * ∑ j, q j * ∑ b, ∑ a,
          (repairRank G (color (x i) a ∪ color (y j) b) P : ℝ)) ≤ 71*(ρ*P.card)/72 := by
  intro G
  letI : Nonempty (Rest u) := ⟨o⟩
  have hg' := root_quartic u hg
  have hn' : 4 ≤ Fintype.card (Option (Rest u)) := by
    rwa [Fintype.card_congr (Equiv.optionSubtypeNe u)]
  have hall : Connected G univ := interior_connected hg' o
  have hc (D) : Connected G D ↔ Away g u D :=
    Iff.trans ⟨away_of_interior,fun h' => h'.interior o⟩ rootGraph_away
  obtain ⟨A,hm,_⟩ := hC.ordinary_pairs hr hi o.property hu
  obtain ⟨K,hK,hy⟩ := A.flexible_rates hm hg hl h6 hn hr hi s k hf
  let d := if s = 0 then r k else f
  obtain ⟨F,hF,hcF,hR⟩ := comparison_tree hall h.prices.1 d
  let B := F ∪ K ∪ star g u
  have hmk (v : Rest u) : ∃ a ∈ star (rootGraph u g) (some v),
      ∃ b ∈ star (rootGraph u g) (some v), 2/3 ≤ sep p x a b := by
    rw [live_root_star]
    exact hC.marked v.val (by simpa using v.property)
  have ht (t : ℝ) (P : Finset E) (ht' : 0 ≤ t) (hp : ∀ a, a ∈ P ↔ t < w a) :
      P.card ≤ 6 * (P \ B).card := by
    have hle := h.relabel_root.tree_two_extra hg' (root_six u h6) hn' hmk o hF hcF hK t P ht' hp
    rw [show star (rootGraph u g) none = star g u from live_root_star u g none] at hle
    exact hle
  obtain ⟨hb,hp⟩ := h.outside_mean 6 (by decide) ht
  norm_num only [Nat.cast_ofNat] at hb hp
  obtain ⟨J,hJ,q,y,hq,he,hroot,hsep,hcharge,hrates⟩ :=
    hy Bᶜ (disjoint_left.mpr fun _ h' hk => mem_compl.mp h' (mem_union_left _
      (mem_union_right _ hk))) (disjoint_left.mpr fun _ h' hk => mem_compl.mp h'
        (mem_union_right _ hk))
  refine ⟨J,hJ,q,y,hq,he,hroot,hsep,hcharge,?_⟩
  have hs (i) (hpos : 0 < p i) :
      (2 - 3*(7/12:ℝ)) * (∑ a ∈ H i \ B, w a) ≤ 3 * ∑ j, q j * ((∑ a ∈ H i, w a) -
        ∑ b, ∑ a, fee G w (color (x i) a ∪ color (y j) b)) ∧
      ∀ (t : ℝ) (P : Finset E), 0 ≤ t → (∀ a, a ∈ P ↔ t < w a) →
        (2 - 3*(7/12:ℝ)) * ((H i ∩ (P \ B)).card : ℝ) ≤
          3 * ∑ j, q j * (((H i ∩ P).card : ℝ) -
            ∑ b, ∑ a, (repairRank G (color (x i) a ∪ color (y j) b) P : ℝ)) := by
    have hH (a) := (hc _).mpr (h.away i a)
    have hmin (D) (hD : ∀ a, Connected G (color (x i) a ∪ D)) :=
      h.cheapest i hpos D (fun a => (hc _).mp (hD a))
    obtain ⟨R,hr,her,hcR,hmR⟩ := hR _ _ hH hmin
    have hdis : R ∩ Bᶜ = ∅ := disjoint_iff_inter_eq_empty.mp
      (disjoint_left.mpr fun a ha hb => mem_compl.mp hb
        (mem_union_left _ (mem_union_left _ (hr ha))))
    have hh := selective_credit (by norm_num : (0:ℝ) ≤ 7/12) hall hcR hmR hH hmin her hq
      h.prices.1 hrates
    have hb' (P) : (H i \ B) ∩ P = H i ∩ (P \ B) := by
      ext
      simp only [mem_sdiff,mem_inter]
      tauto
    simpa only [hdis,empty_inter,card_empty,Nat.cast_zero,sum_empty,mul_zero,sub_zero,
      show H i ∩ Bᶜ = H i \ B by ext; simp,hb'] using hh
  refine ⟨mean_discount h.mass hq h.repair_mean hb (fun i hi => (hs i hi).1),?_⟩
  intro t P ht' hP
  have hnP : (∑ i, p i * ((H i ∩ P).card : ℝ)) = ρ * P.card := by
    rw [count_repairs,sum_congr rfl (fun a ha => h.paid a (ht'.trans_lt ((hP _).mp ha))),
      sum_const,nsmul_eq_mul,mul_comm]
  exact mean_discount h.mass hq hnP (hp t P ht' hP) (fun i hi => (hs i hi).2 t P ht' hP)

/-- A failed comparison needs a large credit in the reverse direction.
The price of the difference must also pay for half the initial credit
and the second discount. One level must satisfy the two bounds together. -/
theorem BalancedTest.reverse_credit {γ : ℝ}
    (h : BalancedTest g u r s w
      (fun y => (∑ v, C v y) + γ * (2 - 3 * diff (y (r k)) (y f))) ρ p x H)
    (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (o : Rest u)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (hf : f ∉ star g u)
    (hC : TightStars g {u} C p x) (hu : C u = fun _ => 0) :
    let G := interior (rootGraph u g) o
    ∃ (J : Type) (_ : Fintype J) (q : J → ℝ) (y : J → E → Bool),
      q ∈ stdSimplex ℝ J ∧ (∀ j, Parity g (y j)) ∧
      RootMass s q (fun j => cutState (y j ∘ r)) ∧
      sep q y (r k) f = 2/3 ∧ (∀ v, (∑ j, q j * C v (y j)) ≤ 0) ∧
      let β := ρ/72 - (∑ j, q j * ∑ v, C v (y j))/6
      let α := ρ/144 - (∑ j, q j * ∑ v, C v (y j))/6
      let L (F : Finset E → ℝ) (b : I → J → Bool) :=
        ∑ i, p i * ∑ j, q j * ((∑ a, F (color (fun e => x i e ^^ y j e) a)) +
          (F ∅ + F (color (x i) (b i j)) - ∑ a, F (color (x i) (b i j) ∩ color (y j) a)))
      (∀ b, L (fee G w) b ≤ fee G w ∅ - α) ∧
      β ≤ (∑ j, q j * ∑ b, fee G w (color (y j) b)) -
        (∑ i, p i * ∑ j, q j * ∑ b, ∑ a, fee G w (color (x i) a ∪ color (y j) b)) ∧
      ∃ (t : ℝ) (P : Finset E), 0 ≤ t ∧ (∀ a, a ∈ P ↔ t < w a) ∧ P.Nonempty ∧
        (∀ b, L (fun D => (repairRank G D P : ℝ)) b ≤ repairRank G ∅ P - α * P.card) ∧
        β * P.card ≤ (∑ j, q j * ∑ b, (repairRank G (color (y j) b) P : ℝ)) -
          ∑ i, p i * ∑ j, q j * ∑ b, ∑ a,
            (repairRank G (color (x i) a ∪ color (y j) b) P : ℝ) := by
  intro G
  letI : Nonempty (Rest u) := ⟨o⟩
  have hall : Connected G univ := interior_connected (root_quartic u hg) o
  have hc (D) : Connected G D ↔ Away g u D :=
    Iff.trans ⟨away_of_interior,fun h' => h'.interior o⟩ rootGraph_away
  obtain ⟨J,hJ,q,y,hq,hy,hm,hsep,hprice,hcost,hcount⟩ :=
    h.marked_credit hg hl h6 hn o hr hi k hf hC hu
  have he : (∑ j, q j * ((∑ v, C v (y j)) +
      γ * (2 - 3 * diff (y j (r k)) (y j f)))) = ∑ j, q j * ∑ v, C v (y j) := by
    simp only [mul_add,sum_add_distrib,mul_left_comm (q _) γ,← mul_sum _ _ γ,
      comparison_mean hq y,hsep]
    ring
  have hf' := h.floor.alternative_fee hall hc hq hy hm
  simp only [mul_add,sum_add_distrib,mul_left_comm (q _) (6:ℝ),← mul_sum _ _ (6:ℝ),
    h.prices.2] at hf'
  simp only [mul_add,sum_add_distrib] at he
  refine ⟨J,hJ,q,y,hq,hy,hm,hsep,hprice,?_,?_,?_⟩
  · intro b
    have hs := mean_half_credit hall h.prices.1 h.mass hq x y b
    have hm' := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
      (free_repair_le hall (fun a => (hc _).mpr (h.away i a)) ∅ w) (h.mass.1 i)
    simp only [union_empty,sdiff_empty,h.repair_mean] at hm'
    linarith only [hs,hf',he,hcost,hm']
  · linarith only [hf',he,hcost]
  obtain ⟨t,P,ht,hp,hne,hl⟩ := h.alternative_rank hall hc hq hy hm
  simp only [mul_add,sum_add_distrib] at hl
  rw [he] at hl
  refine ⟨t,P,ht,hp,hne,?_,by linarith only [hl,hcount t P ht hp]⟩
  intro b
  have hs := mean_half_credit (w := fun e => if e ∈ P then 1 else 0)
    hall (fun _ => ite_nonneg zero_le_one le_rfl) h.mass hq x y b
  simp only [fee_paid_set hall] at hs
  linarith only [hs,hl,hcount t P ht hp,h.rank_bound hall hc P]

#print axioms BalancedTest.marked_credit
#print axioms BalancedTest.reverse_credit
end
end RailBridge.Paired
