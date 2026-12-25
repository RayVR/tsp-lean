import TreeObstruction
import WeakRates

/-!
# A direct bound at a contracted vertex

Two protected edges can always stay out of the first tree. At most
two further edges must keep the higher frequency. Only their price
to reconnect the forest can affect the result.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u t : V} {r : Fin 4 → E} {s k : Fin 4}
    {f : E} {C : V → (E → Bool) → ℝ} {w : E → ℝ}
    {ρ : ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}

omit [Fintype V] in
private theorem omit_root_loops (o : Rest u) (f : E) (T : Finset E)
    (h : Connected (interior (rootGraph u g) o) (Tᶜ.erase f)) :
    Connected (interior (rootGraph u g) o) (insert f (star g u)ᶜ \ insert f T) := by
  intro z hz
  apply h z
  intro e he
  by_cases hu : e ∈ star g u
  · change e ∈ star g ((Equiv.optionSubtypeNe u) none) at hu
    rw [← live_root_star] at hu
    rcases ha : rootGraph u g e with ⟨_|i,_|j⟩ <;> simp [star,interior,ha] at hu ⊢
  obtain ⟨he',ht⟩ := mem_erase.mp he
  exact hz e (by simp [hu,he',mem_compl.mp ht])

/-- Select the two edges after the prices are known. The same
selection works for all levels. The penalty is a tree completion. -/
theorem BalancedTest.weak_tree_obstruction {γ : ℝ}
    (h : BalancedTest g u r s w
      (fun y => (∑ v, C v y) + γ * (2 - 3 * diff (y (r k)) (y f))) ρ p x H)
    (P : PairCharges g u C)
    (hm : ∀ v, v ≠ t → ∃ m : Fin 3, ∀ j, j ≠ m → P.a v j ≤ 0)
    (ht : t ≠ u) (ht' : P.a t 2 ≤ 0) (hf : P.d t 1 = f)
    (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (hef : r k ≠ f)
    (o : Rest u) :
    let G := interior (rootGraph u g) o
    ∃ K : Finset E, K.card ≤ (if s = 0 then (if f ∈ star g u then 2 else 4) else 3) ∧
      ∀ L : Finset E, L.card ≤ 2 →
      ∃ R, Connected G (R ∪ (K \ L)) ∧
      ∃ (J : Type) (_ : Fintype J) (q : J → ℝ) (y : J → E → Bool),
        q ∈ stdSimplex ℝ J ∧ (∀ j, Parity g (y j)) ∧
        RootMass s q (fun j => cutState (y j ∘ r)) ∧
        sep q y (r k) f = 2/3 ∧ (∀ v, (∑ j, q j * C v (y j)) ≤ 0) ∧
        let B := 6 * ρ - ∑ j, q j * ∑ v, C v (y j)
        6 * ρ ≤ B ∧ B + 3 * w f ≤ 5 * fee G w ∅ + fee G w R ∧
        (∀ (l : ℝ) (D : Finset E), 0 ≤ l → (∀ a, a ∈ D ↔ l < w a) →
          6 * (∑ j, q j * ∑ b, (repairRank G (color (y j) b) D : ℝ)) +
            (if f ∈ D then 3 else 0) ≤ 5 * (repairRank G ∅ D : ℝ) + repairRank G R D) ∧
        ∃ (l : ℝ) (D : Finset E), 0 ≤ l ∧ (∀ a, a ∈ D ↔ l < w a) ∧ D.Nonempty ∧
          B * D.card + (if f ∈ D then 3 else 0) ≤
            5 * (repairRank G ∅ D : ℝ) + repairRank G R D := by
  intro G
  obtain ⟨K,hK,hrow⟩ := P.weak_rates hm ht ht' hf hg hl h6 hn hr hi s k hef
  refine ⟨K,hK,fun L hL => ?_⟩
  have hkl : K ⊆ L ∪ (K \ L) := by
    intro a ha
    by_cases h : a ∈ L <;> simp [h,ha]
  obtain ⟨T,hT,hU,hu,J,hJ,q,y,hq,hy,hroot,hsep,hprice,hrate⟩ :=
    tree_cover hg h6 hn o hL hkl hrow
  have hA : insert f T ⊆ insert f (star g u)ᶜ :=
    insert_subset_insert f (fun _ he => mem_compl.mpr (disjoint_left.mp hu he))
  let R := insert f (T \ (K \ L))
  have hc : Connected G (R ∪ (K \ L)) := by
    apply connected_mono hT
    intro e he
    rcases mem_insert.mp he with he|he
    · exact mem_union_left _ (mem_insert.mpr (.inl he))
    by_cases hk : e ∈ K \ L
    · exact mem_union_right _ hk
    exact mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨he,hk⟩))
  exact ⟨R,hc,J,hJ,q,y,hq,hy,hroot,hsep,hprice,
    h.tree_bounds hg o hA hT (omit_root_loops o f T hU) hq hy hroot hsep hprice hrate⟩

#print axioms BalancedTest.weak_tree_obstruction

omit [Fintype E] in
private theorem highest_edge (K : Finset E) (w : E → ℝ) :
    ∃ L ⊆ K, L.card ≤ 1 ∧ ∀ (l : ℝ) (D : Finset E), (∀ a, a ∈ D ↔ l < w a) →
      ((K \ L) ∩ D).card = (K ∩ D).card - 1 := by
  by_cases h : K.Nonempty
  · obtain ⟨a,ha,hmax⟩ := exists_max_image K w h
    refine ⟨{a},singleton_subset_iff.mpr ha,by simp,fun l D hp => ?_⟩
    rw [show (K \ {a}) ∩ D = (K ∩ D).erase a by ext; simp [and_comm,and_assoc,and_left_comm]]
    by_cases hd : a ∈ D
    · exact card_erase_of_mem (mem_inter.mpr ⟨ha,hd⟩)
    have hz : K ∩ D = ∅ := eq_empty_of_forall_not_mem fun b hb =>
      hd ((hp _).mpr (((hp b).mp (mem_inter.mp hb).2).trans_le (hmax b (mem_inter.mp hb).1)))
    simp [hz]
  rw [not_nonempty_iff_eq_empty.mp h]
  exact ⟨∅,Subset.rfl,by simp,by simp⟩

/-- One set of exceptions remains after the two most expensive
protected edges get priority. The count at each level is exact. -/
theorem BalancedTest.weak_tree_levels {γ : ℝ}
    (h : BalancedTest g u r s w
      (fun y => (∑ v, C v y) + γ * (2 - 3 * diff (y (r k)) (y f))) ρ p x H)
    (P : PairCharges g u C)
    (hm : ∀ v, v ≠ t → ∃ m : Fin 3, ∀ j, j ≠ m → P.a v j ≤ 0)
    (ht : t ≠ u) (ht' : P.a t 2 ≤ 0) (hf : P.d t 1 = f)
    (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (hef : r k ≠ f)
    (o : Rest u) :
    let G := interior (rootGraph u g) o
    ∃ K Z : Finset E, K.card ≤ (if s = 0 then (if f ∈ star g u then 2 else 4) else 3) ∧
      Z ⊆ K ∧ (∀ (l : ℝ) (D : Finset E), (∀ a, a ∈ D ↔ l < w a) →
        (Z ∩ D).card = (K ∩ D).card - 2) ∧
      1 + 3 * w f < 5 * fee G w ∅ + ∑ e ∈ Z, w e ∧
      ∃ (l : ℝ) (D : Finset E), 0 ≤ l ∧ (∀ a, a ∈ D ↔ l < w a) ∧ D.Nonempty ∧
        D.card + (if f ∈ D then 3 else 0) < 5 * repairRank G ∅ D + ((K ∩ D).card - 2) := by
  intro G
  have hall : Connected G univ := interior_connected (root_quartic u hg) o
  obtain ⟨K,hK,hrow⟩ := h.weak_tree_obstruction P hm ht ht' hf hg hl h6 hn hr hi hef o
  obtain ⟨L,_,hL,h₁⟩ := highest_edge K w
  obtain ⟨B,_,hB,h₂⟩ := highest_edge (K \ L) w
  have h₃ : (L ∪ B).card ≤ 2 := (card_union_le L B).trans (by omega)
  let Z := K \ (L ∪ B)
  have hz (l : ℝ) (D) (hp : ∀ a, a ∈ D ↔ l < w a) : (Z ∩ D).card = (K ∩ D).card - 2 := by
    have he : Z = (K \ L) \ B := by ext; simp [Z,not_or,and_assoc]
    rw [he,h₂ l D hp,h₁ l D hp]
    omega
  obtain ⟨R,hR,_,_,q,y,_,_,_,_,_,hb,hc,_,l,D,hl,hp,hne,hd⟩ := hrow (L ∪ B) h₃
  have hρ := h.high
  have hpos : 1 < 6 * ρ - ∑ i, q i * ∑ v, C v (y i) := by linarith only [hρ,hb]
  refine ⟨K,Z,hK,sdiff_subset,hz,?_,l,D,hl,hp,hne,?_⟩
  · have hfee : fee G w R ≤ ∑ e ∈ Z, w e := fee_le hall hR
    linarith only [hpos,hc,hfee]
  have hrank : (repairRank G R D : ℝ) ≤ (↑((Z ∩ D).card) : ℝ) := by
    exact_mod_cast repair_rank_le hall hR D
  have hd' := mul_lt_mul_of_pos_right hpos (show 0 < (D.card : ℝ) by exact_mod_cast card_pos.mpr hne)
  rw [one_mul] at hd'
  rw [← hz l D hp]
  by_cases he : f ∈ D
  · rw [if_pos he] at hd ⊢
    exact_mod_cast (show (D.card : ℝ) + 3 < 5 * repairRank G ∅ D + (Z ∩ D).card by
      linarith only [hd,hd',hrank])
  rw [if_neg he] at hd ⊢
  exact_mod_cast (show (D.card : ℝ) + 0 < 5 * repairRank G ∅ D + (Z ∩ D).card by
    linarith only [hd,hd',hrank])

#print axioms BalancedTest.weak_tree_levels
end
end RailBridge.Paired
