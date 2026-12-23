import PriceRays

/-!
# Edge counts for the rank after root deletion

The partition pays one sixth for each interior edge between parts.
Each partition has two or more such edges for each unit of rank.
-/

namespace RailBridge.Paired
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

theorem interior_count (hg : Quartic g) (r : V) (P : Finset E) (f : V → V)
    (hf : ∀ e ∉ P, f (interior g r e).1 = f (interior g r e).2) :
    2 * ((univ.image f).card - 1) ≤ P.card := by
  let F := Option.map f
  have hset : univ.image F = insert none ((univ.image f).image some) := by
    ext i
    simp only [mem_insert,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨_|v,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨_,⟨v,rfl⟩,rfl⟩
    · rintro (rfl|⟨_,⟨v,rfl⟩,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some v,rfl⟩
  have hcard : (univ.image F).card = (univ.image f).card + 1 := by
    rw [hset,card_insert_of_not_mem (by simp),card_image_of_injective _ (Option.some_injective V)]
  have hsize : 1 < (univ.image F).card := by
    have hpos : 0 < (univ.image f).card := card_pos.mpr ⟨_,mem_image_of_mem f (mem_univ r)⟩
    omega
  have he := count_crossing_edges hg.cuts (P ∪ star g none) F (by
    intro e h
    rw [mem_union,not_or] at h
    have hu := hf e h.1
    have hv := h.2
    rcases hde : g e with ⟨_|i,_|j⟩ <;>
      simp [hde,F,interior,star] at hu hv ⊢
    exact hu) hsize
  have hk := card_union_le P (star g none)
  rw [hg.degree] at hk
  omega

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem interior_change (g : E → Option V × Option V) (r r' : V) {A : Finset E}
    (hc : Connected (interior g r) A) : Connected (interior g r') A := by
  intro f hf
  apply hc f
  intro d hd
  have h := hf d hd
  rcases he : g d with ⟨_|u,_|v⟩ <;> simp [he,interior] at h ⊢
  exact h

theorem interior_connected (hg : Quartic g) (r : V) :
    Connected (interior g r) univ := by
  intro f hf u v
  by_contra h
  let F := fun i => if f i = f u then u else v
  have hn : u ≠ v := fun he => h (congrArg f he)
  have hc := interior_count hg r ∅ F (fun d _ => by simp [F,hf d (mem_univ _)])
  have hsub : {u,v} ⊆ univ.image F := by
    intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · exact mem_image.mpr ⟨j,mem_univ _,by simp [F]⟩
    · rw [mem_singleton.mp h']
      exact mem_image.mpr ⟨v,mem_univ _,by simp [F,Ne.symm h]⟩
  have hs := card_le_card hsub
  rw [card_pair hn] at hs
  rw [card_empty] at hc
  omega

#print axioms interior_count
#print axioms interior_connected

/-- An upper bound on the missing rank, with one sixth for each edge in the test set. -/
def EdgeRank {I : Type} [Fintype I] (a : E → V × V) (p : I → ℝ) (x : I → E → Bool) : Prop :=
  PartitionBounds (fun _ : I × Bool => a) (fun i => color (x i.1) i.2)
    (fun i => p i.1) (fun _ => 1/6)

theorem ColorRank.edge {I : Type} [Fintype I] {p : I → ℝ} {x : I → E → Bool}
    (hg : Quartic g) (r : V) (hr : ColorRank (interior g r) p x) :
    EdgeRank (interior g r) p x := by
  letI : Nonempty V := ⟨r⟩
  apply RankBound.partition hr
  intro P f hf
  rw [sum_const,nsmul_eq_mul]
  have h : (2:ℝ) * (((univ.image f).card - 1 : ℕ) : ℝ) ≤ P.card := by
    exact_mod_cast interior_count hg r P f hf
  linarith

#print axioms ColorRank.edge
end
end RailBridge.Paired

/-!
# Root tests with two constraints at each vertex

A law gives the specified state probabilities at the root.
Each other vertex has two pair constraints.
A partition pays one sixth for each edge between its parts.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

def EdgeLaw (g : E → Option V × Option V) (A B C : V → E)
    (e : Fin 4 → E) (u : Fin 4 → ℝ) : Prop :=
  ∃ (r : V) (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, Parity g (x i)) ∧
    EdgeRank (interior g r) p x ∧
    (∀ v, 2/3 ≤ sep p x (A v) (B v)) ∧ (∀ v, sep p x (A v) (C v) ≤ 2/3) ∧
    ∀ k, (∑ i, if cutState (x i ∘ e) = k then p i else 0) = u k

def EdgeResponses (g : E → Option V × Option V) : Prop :=
  ∀ A B C : V → E, (∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧
    C v ∈ star g (some v) ∧ A v ≠ B v ∧ A v ≠ C v ∧ B v ≠ C v) →
    ∀ e, Ports g e → RootTests (EdgeLaw g A B C e)

theorem Responds.edge (hg : Quartic g) (hr : Responds g) : EdgeResponses g := by
  intro A B C h e he
  obtain ⟨r,hr'⟩ := hr A B (fun v => ⟨(h v).1,(h v).2.1,(h v).2.2.2.1⟩) e he
  apply root_tests_of_omit
  intro s
  obtain ⟨I,t,p,x,hp,ht,hx,hb,hd,hu,hs⟩ := hr' s
  exact ⟨r,I,t,p,x,hp,ht,hx,ColorRank.edge hg r hb,fun v => (hd v).ge,
    fun v => hu v _ (h v).1 _ (h v).2.2.1,hs⟩

theorem repair_levels {I : Type} [Fintype I] {p : I → ℝ} {x : I → E → Bool}
    (hg : Quartic g) (r : V) (hp : ∀ i, 0 ≤ p i) {w : E → ℝ} (hw : ∀ d, 0 ≤ w d)
    (hr : ∀ t : ℝ, 0 ≤ t → ∀ P : Finset E, P = univ.filter (fun e => t < w e) →
      ∀ f : I × Bool → V → V,
      (∀ i e, e ∈ color (x i.1) i.2 ∨ e ∉ P →
        f i (interior g r e).1 = f i (interior g r e).2) →
      (∑ i, p i.1 * (((univ.image (f i)).card - 1 : ℕ) : ℝ)) ≤ ∑ _ ∈ P, (1:ℝ)/6) :
    ∃ H : I → Finset E, (∀ i v b, Connected (interior g v) (color (x i) b ∪ H i)) ∧
      6 * (∑ i, p i * ∑ e ∈ H i, w e) ≤ ∑ e, w e := by
  letI : Nonempty V := ⟨r⟩
  obtain ⟨F,hF,hcost⟩ := joint_fee_levels (S := fun i : I × Bool => color (x i.1) i.2)
    (b := fun _ => 1/6) (fun _ => interior_connected hg r)
    (fun i : I × Bool => hp i.1) w hw hr
  let H := fun i => F (i,true) ∪ F (i,false)
  refine ⟨H,?_,?_⟩
  · intro i v b
    apply interior_change _ r v
    apply connected_mono (hF (i,b))
    apply union_subset_union (Subset.refl _)
    cases b
    · exact subset_union_right
    · exact subset_union_left
  · rw [Fintype.sum_prod_type] at hcost
    have hle : (∑ i, p i * ∑ e ∈ H i, w e) ≤ ∑ e, 1/6 * w e := by
      refine le_trans (sum_le_sum fun i _ => ?_) hcost
      rw [Fintype.sum_bool,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hp i)
      have h0 := sum_nonneg (s := F (i,true) ∩ F (i,false)) fun d _ => hw d
      exact (le_add_of_nonneg_right h0).trans_eq sum_union_inter
    rw [← mul_sum] at hle
    linarith only [hle]

theorem EdgeRank.repair {I : Type} [Fintype I] {p : I → ℝ} {x : I → E → Bool}
    (hg : Quartic g) {r : V} (hr : EdgeRank (interior g r) p x) (hp : ∀ i, 0 ≤ p i)
    {w : E → ℝ} (hw : ∀ d, 0 ≤ w d) :
    ∃ H : I → Finset E, (∀ i v b, Connected (interior g v) (color (x i) b ∪ H i)) ∧
      6 * (∑ i, p i * ∑ e ∈ H i, w e) ≤ ∑ e, w e :=
  repair_levels hg r hp hw fun _ _ P _ => hr P

#print axioms repair_levels
#print axioms Responds.edge
#print axioms EdgeRank.repair

/-- A distribution with a common repair for the two colors at the given prices. -/
def PaidLaw (g : E → Option V × Option V) (A B C : V → E)
    (e : Fin 4 → E) (w : E → ℝ) (u : Fin 4 → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool) (H : I → Finset E),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, Parity g (x i)) ∧
    (∀ i v b, Connected (interior g v) (color (x i) b ∪ H i)) ∧
    6 * (∑ i, p i * ∑ d ∈ H i, w d) ≤ ∑ d, w d ∧
    (∀ v, 2/3 ≤ sep p x (A v) (B v)) ∧ (∀ v, sep p x (A v) (C v) ≤ 2/3) ∧
    ∀ k, (∑ i, if cutState (x i ∘ e) = k then p i else 0) = u k

theorem EdgeLaw.paid {A B C : V → E} {e : Fin 4 → E} {w : E → ℝ} {u : Fin 4 → ℝ}
    (hg : Quartic g) (hw : ∀ d, 0 ≤ w d) (h : EdgeLaw g A B C e u) :
    PaidLaw g A B C e w u := by
  obtain ⟨_,I,hI,p,x,hp,ht,hx,hb,hl,hu,hroot⟩ := h
  obtain ⟨H,hH,hprice⟩ := EdgeRank.repair hg hb hp hw
  exact ⟨I,hI,p,x,H,hp,ht,hx,hH,hprice,hl,hu,hroot⟩

/-- The cheapest extension exists at each of the four states. -/
theorem PaidLaw.minimum {A B C : V → E} {e : Fin 4 → E} {w : E → ℝ}
    (hg : Quartic g) (cost : (E → Bool) → Finset E → ℝ) (s : Fin 4)
    (h : s ≠ 0 → ∃ u, PaidLaw g A B C e w u ∧ 0 < u s) :
    ∃ x H, Parity g x ∧ cutState (x ∘ e) = s ∧
      (∀ v b, Connected (interior g v) (color x b ∪ H)) ∧
      ∀ y F, Parity g y → cutState (y ∘ e) = s →
        (∀ v b, Connected (interior g v) (color y b ∪ F)) → cost x H ≤ cost y F := by
  classical
  let rows := univ.filter fun t : (E → Bool) × Finset E =>
    Parity g t.1 ∧ cutState (t.1 ∘ e) = s ∧
      ∀ v b, Connected (interior g v) (color t.1 b ∪ t.2)
  have hn : rows.Nonempty := by
    by_cases hs : s = 0
    · refine ⟨(fun _ => false,univ),mem_filter.mpr ⟨mem_univ _,?_,?_,fun v b =>
        connected_mono (interior_connected hg v) subset_union_right⟩⟩
      · intro v
        simp
      · simp [hs,cutState]
    obtain ⟨u,⟨I,hI,p,x,_,_,_,hx,_,_,_,_,hu⟩,hp⟩ := h hs
    rw [← hu] at hp
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    have he : cutState (x i ∘ e) = s := by by_contra hne; simp [hne] at hi
    exact ⟨(x i,univ),mem_filter.mpr ⟨mem_univ _,hx i,he,fun v b => connected_mono
      (interior_connected hg v) subset_union_right⟩⟩
  obtain ⟨⟨x,H⟩,hm,hmin⟩ := exists_min_image rows (fun t => cost t.1 t.2) hn
  obtain ⟨hx,hs,hc⟩ := (mem_filter.mp hm).2
  exact ⟨x,H,hx,hs,hc,fun y F hy he hf => hmin (y,F)
    (mem_filter.mpr ⟨mem_univ _,hy,he,hf⟩)⟩

#print axioms PaidLaw.minimum
end
end RailBridge.Paired
