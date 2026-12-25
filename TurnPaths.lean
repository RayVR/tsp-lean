import TurnPrice

/-!
# Connections between turns in a single color

Only components that meet the turns can change the total deficit.
Count each such component at its first turn in an arbitrary order.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : E → V × V} {T S : Finset V} {P : Finset E}
    {x y : E → Bool} {σ : V → Bool} {r : V → ℕ}

private theorem first_in_part (G : E → V × V) (X : Finset E) (T : Finset V)
    (hr : Function.Injective r) :
    let D := clusters G X univ
    ((T.filter fun v => ∃ u ∈ T, r u < r v ∧ u ∈ D.part v).card + D.parts.card) =
      T.card + (D.parts.filter fun C => Disjoint C T).card := by
  classical
  intro D
  let A := fun v => ∃ u ∈ T, r u < r v ∧ u ∈ D.part v
  have hh : (T.filter fun v => ¬ A v).card =
      (D.parts.filter fun C => ¬ Disjoint C T).card := by
    have hpart (v) : v ∈ D.part v := D.mem_part (mem_univ _)
    apply card_bij (fun v _ => D.part v)
    · exact fun v hv => mem_filter.mpr ⟨D.part_mem.mpr (mem_univ _),
        not_disjoint_iff.mpr ⟨v,hpart v,(mem_filter.mp hv).1⟩⟩
    · intro v hv u hu he
      apply hr
      exact le_antisymm (le_of_not_gt fun hlt => (mem_filter.mp hv).2
        ⟨u,(mem_filter.mp hu).1,hlt,he.symm ▸ hpart u⟩)
        (le_of_not_gt fun hlt => (mem_filter.mp hu).2
          ⟨v,(mem_filter.mp hv).1,hlt,he ▸ hpart v⟩)
    intro C hC
    obtain ⟨hc,hc'⟩ := mem_filter.mp hC
    obtain ⟨v,hv,hmin⟩ := exists_min_image (C ∩ T) r (not_disjoint_iff_nonempty_inter.mp hc')
    have he := D.part_eq_of_mem hc (mem_inter.mp hv).1
    refine ⟨v,mem_filter.mpr ⟨(mem_inter.mp hv).2,?_⟩,he⟩
    rintro ⟨u,hu,hlt,hp⟩
    exact (not_lt_of_ge (hmin u (mem_inter.mpr ⟨he ▸ hp,hu⟩))) hlt
  have ha := filter_card_add_filter_neg_card_eq_card (s := T) A
  have hb := filter_card_add_filter_neg_card_eq_card (s := D.parts) (fun C => Disjoint C T)
  change (T.filter A).card + D.parts.card = _
  omega

private theorem off_turn_part (ht : ∀ v ∉ T, ∀ e ∈ star G v, y e = (x e != σ v))
    (hd : Disjoint S T) {v : V} (hv : v ∈ S) (b : Bool)
    (hc : S ∈ (clusters G (color x b ∪ Pᶜ) univ).parts) :
    S ∈ (clusters G (color y (b != σ v) ∪ Pᶜ) univ).parts := by
  obtain ⟨hne,hsub,hj,hcut⟩ := mem_clusters.mp hc
  have hs (i) (hi : i ∈ S) : σ i = σ v := by
    apply hj i hi v hv
    intro e he
    obtain ⟨hl,hr⟩ := mem_inside.mp (mem_inter.mp he).2
    by_cases h : (G e).1 = (G e).2
    · rw [h]
    have h₁ := ht (G e).1 (disjoint_left.mp hd hl) e (by simp [star,Ne.symm h])
    have h₂ := ht (G e).2 (disjoint_left.mp hd hr) e (by simp [star,h])
    have heq := h₁.symm.trans h₂
    cases hx : x e <;> simpa [hx] using heq
  have he (e) (i) (hi : i ∈ S) (hei : e ∈ star G i) :
      e ∈ color y (b != σ v) ∪ Pᶜ ↔ e ∈ color x b ∪ Pᶜ := by
    have h := ht i (disjoint_left.mp hd hi) e hei
    rw [hs _ hi] at h
    cases hσ : σ v <;> simp [color,h,hσ]
  refine mem_clusters.mpr ⟨hne,hsub,fun i hi j hj' f hf => hj i hi j hj' f ?_,?_⟩
  · intro e he'
    by_cases h : (G e).1 = (G e).2
    · rw [h]
    obtain ⟨hx,hu⟩ := mem_inter.mp he'
    exact hf e (mem_inter.mpr ⟨(he e _ (mem_inside.mp hu).1
      (by simp [star,Ne.symm h])).mpr hx,hu⟩)
  apply disjoint_left.mpr
  intro e hmem hcross
  apply disjoint_left.mp hcut _ hcross
  have h := (mem_across.mp hcross).2.2
  by_cases hi : (G e).1 ∈ S
  · have hn : (G e).2 ∉ S := fun hn => h (iff_of_true hi hn)
    exact (he e _ hi (by simp [star,show (G e).2 ≠ (G e).1 from fun he => hn (he.symm ▸ hi)])).mp hmem
  have hn : (G e).2 ∈ S := by_contra fun hn => h (iff_of_false hi hn)
  exact (he e _ hn (by simp [star,show (G e).1 ≠ (G e).2 from fun he => hi (he.symm ▸ hn)])).mp hmem


private theorem off_turn_count (ht : ∀ v ∉ T, ∀ e ∈ star G v, y e = (x e != σ v))
    (P : Finset E) :
    let N (a : E → Bool) (b) := (clusters G (color a b ∪ Pᶜ) univ).parts
    (∑ b, ((N x b).filter fun C => Disjoint C T).card) =
      ∑ b, ((N y b).filter fun C => Disjoint C T).card := by
  classical
  intro N
  have ht' : ∀ v ∉ T, ∀ e ∈ star G v, x e = (y e != σ v) := by
    intro v hv e he
    rw [ht v hv e he]
    cases h : σ v <;> simp
  have hc (a : E → Bool) (b : Bool) :
      ((N a b).filter fun C => Disjoint C T).card =
        ∑ C : Finset V, if C ∈ N a b ∧ Disjoint C T then (1 : ℕ) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
    ext
    simp
  simp only [hc]
  rw [sum_comm,sum_comm (f := fun b C => if C ∈ N y b ∧ Disjoint C T then 1 else 0)]
  refine sum_congr rfl fun C _ => ?_
  by_cases hd : Disjoint C T
  · by_cases hn : C.Nonempty
    · obtain ⟨v,hv⟩ := hn
      have heq (b) : C ∈ N x b ↔ C ∈ N y (b != σ v) := by
        refine ⟨off_turn_part ht hd hv b,fun h => ?_⟩
        have h' := off_turn_part ht' hd hv (b != σ v) h
        simpa only [show ((b != σ v) != σ v) = b from by cases σ v <;> simp] using h'
      simp only [heq,Fintype.sum_bool]
      cases h : σ v <;> simp [add_comm]
    have h (a b) : C ∉ N a b := fun h => hn ((clusters G _ univ).nonempty_of_mem_parts h)
    simp [h]
  simp [hd]

variable [Nonempty V]

/-- At each paid set, count a turn in each color that connects it to an
earlier turn. Different orders can apply to each color and each row. -/
theorem turn_links (hall : Connected G univ) (T : Finset V)
    {k : (E → Bool) → Bool → V → ℕ} (hk : ∀ a b, Function.Injective (k a b)) :
    ∃ A : (E → Bool) → Bool → Finset E → Finset V,
      (∀ a b P v, v ∈ A a b P ↔ v ∈ T ∧ ∃ u ∈ T, k a b u < k a b v ∧
        ∀ f : V → Bool, (∀ e, e ∉ P ∨ a e = b → f (G e).1 = f (G e).2) → f v = f u) ∧
      (∀ a b, Antitone (A a b)) ∧
      ∀ x y (σ : V → Bool), (∀ v ∉ T, ∀ e ∈ star G v, y e = (x e != σ v)) →
        ∀ P, (∑ b, repairRank G (color x b) P) + (∑ b, (A x b P).card) =
          (∑ b, repairRank G (color y b) P) + (∑ b, (A y b P).card) := by
  classical
  let D (a : E → Bool) (b) (P : Finset E) := clusters G (color a b ∪ Pᶜ) univ
  let A a b P := T.filter fun v =>
    ∃ u ∈ T, k a b u < k a b v ∧ u ∈ (D a b P).part v
  have hm (a b P v) : v ∈ A a b P ↔ v ∈ T ∧ ∃ u ∈ T, k a b u < k a b v ∧
      ∀ f : V → Bool, (∀ e, e ∉ P ∨ a e = b → f (G e).1 = f (G e).2) → f v = f u := by
    simp [A,D,mem_part,paths,color,or_comm]
  refine ⟨A,hm,fun a b P Q hpq v h => ?_,fun x y σ ht P => ?_⟩
  · obtain ⟨hv,u,hu,hlt,hcon⟩ := (hm a b Q v).mp h
    exact (hm ..).mpr ⟨hv,u,hu,hlt,fun f hf => hcon f fun e he =>
      hf e (he.imp_left (mt (@hpq e)))⟩
  have hh (a b) : repairRank G (color a b) P + (A a b P).card + 1 =
      T.card + ((D a b P).parts.filter fun C => Disjoint C T).card := by
    have h := first_in_part G (color a b ∪ Pᶜ) T (hk a b)
    dsimp only at h
    rw [parts_repair hall] at h
    exact (by rw [add_right_comm,add_comm,← add_assoc]; exact h)
  have h (a) := sum_congr (s₁ := (univ : Finset Bool)) rfl (fun b _ => hh a b)
  have h' := off_turn_count ht P
  dsimp only [D] at h
  dsimp only at h'
  have hx := h x
  have hy := h y
  simp only [sum_add_distrib] at hx hy
  omega

#print axioms turn_links


variable {w : E → ℝ}

/-- Order the turns separately for each color. The price of a turn after the first
is the lowest threshold for a path to a previous turn in that color. The change in
the sum of these prices equals the change in the minimum repair price. -/
theorem turn_path_prices (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e) (T : Finset V)
    {k : (E → Bool) → Bool → V → ℕ} (hk : ∀ a b, Function.Injective (k a b)) :
    ∃ a : (E → Bool) → Bool → V → ℝ, (∀ x b v, 0 ≤ a x b v) ∧
      (∀ x b v l, 0 ≤ l → (a x b v ≤ l ↔ v ∈ T → (∃ u ∈ T, k x b u < k x b v) →
        ∃ u ∈ T, k x b u < k x b v ∧
          ∀ f : V → Bool, (∀ e, w e ≤ l ∨ x e = b → f (G e).1 = f (G e).2) → f v = f u)) ∧
      ∀ x y (σ : V → Bool), (∀ v ∉ T, ∀ i ∈ star G v, y i = (x i != σ v)) →
        ∀ f : E → ℝ, (∀ l : ℝ, 0 ≤ l → ∀ P : Finset E, (∀ e, e ∈ P ↔ l < w e) →
          (∑ e ∈ P, f e) = (∑ b, (repairRank G (color y b) P : ℝ)) -
            ∑ b, (repairRank G (color x b) P : ℝ)) →
        (∑ e, w e * f e) = (∑ b, ∑ v, a y b v) - ∑ b, ∑ v, a x b v := by
  classical
  obtain ⟨A,hm,ha,he⟩ := turn_links hall T hk
  choose a hn hcut using fun x b v => position_price hw (ha x b) v
  have hfree (x b v) : v ∈ A x b ∅ ↔ v ∈ T ∧ ∃ u ∈ T, k x b u < k x b v := by
    rw [hm]
    refine and_congr_right fun _ => ?_
    constructor
    · exact fun ⟨u,hu,hlt,_⟩ => ⟨u,hu,hlt⟩
    exact fun ⟨u,hu,hlt⟩ => ⟨u,hu,hlt,fun f hf =>
      hall f (fun e _ => hf e (.inl (by simp))) v u⟩
  refine ⟨a,hn,fun x b v l hl => ?_,fun x y σ ht f hf => ?_⟩
  · rw [← not_lt,hcut x b v l hl (univ.filter fun i => l < w i) (by simp),
      mem_sdiff,hfree,hm]
    simp only [mem_filter,mem_univ,true_and,not_lt]
    exact ⟨fun h hv hp => by_contra fun hn => h ⟨⟨hv,hp⟩,fun q => hn q.2⟩,
      fun h hh => hh.2 ⟨hh.1.1,h hh.1.1 hh.1.2⟩⟩
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply shift_price hw f (fun i : Bool × V => hn x i.1 i.2) (fun i : Bool × V => hn y i.1 i.2)
  intro l hl
  let P := univ.filter fun i => l < w i
  have hp (i) : i ∈ P ↔ l < w i := by simp [P]
  have hsize (z : E → Bool) :
      (univ.filter fun i : Bool × V => l < a z i.1 i.2).card + (∑ b, (A z b P).card) =
        ∑ b, (A z b ∅).card := by
    rw [card_filter,Fintype.sum_prod_type,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [hcut z b _ l hl P hp]
    simp only [← card_filter,filter_mem_eq_inter,univ_inter]
    exact card_sdiff_add_card_eq_card (ha z b (empty_subset P))
  have he' := he x y σ ht ∅
  have hz (S : Finset E) : repairRank G S ∅ = 0 :=
    (repairRank_eq_zero_iff hall _ _).mpr (by rw [compl_empty,union_eq_right.mpr (subset_univ _)]; exact hall)
  simp only [hz,sum_const_zero,zero_add] at he'
  have ht' := he x y σ ht P
  have hx := hsize x
  have hy := hsize y
  rw [hf l hl P hp,← Nat.cast_sum,← Nat.cast_sum,sub_eq_sub_iff_add_eq_add]
  exact_mod_cast (by omega :
    (∑ b, repairRank G (color y b) P) + (univ.filter fun i : Bool × V => l < a x i.1 i.2).card =
    (univ.filter fun i : Bool × V => l < a y i.1 i.2).card + ∑ b, repairRank G (color x b) P)

#print axioms turn_path_prices
end
end RailBridge.Paired
