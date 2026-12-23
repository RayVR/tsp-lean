import ManyPairs.VertexTours
import ManyPairs.RateSearch
import QuarticWalkCost
import WalkLowerMetric

/-!
# Degree bound on a prescribed vertex set

Map each paid vertex to itself. Map each other vertex to its component label.
The two possible labels account for the two spare units in the quotient estimate.
A second proof permits any number of free components when the edges that touch them
and the parallel pairs need at most one more edge to connect all vertices.
-/

namespace RailBridge.Paired
open Finset FractionalCuts TSPRealTours
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The paid vertices and two zero-cost classes give at most `S.card + 2` classes. -/
private theorem zero_component_partition
    (c : V → V → ℝ) (S : Finset V) (color : V → Bool)
    (hdiag : ∀ i, c i i = 0)
    (hzero_same_color : ∀ i j, i ∉ S → j ∉ S → color i = color j → c i j = 0) :
    ∃ (Q : Type) (_ : Fintype Q) (π : V → Q) (a : Q → ℝ),
      Function.Surjective π ∧
      (∀ i j, π i = π j → c i j = 0) ∧
      (∀ i, a (π i) = if i ∈ S then (1 : ℝ) else 0) ∧
      (∀ i j, π i = π j → i ≠ j → a (π i) = 0) ∧
      Fintype.card Q ≤ S.card + 2 := by
  let q : V → Sum ↥S Bool := fun i =>
    if hi : i ∈ S then .inl ⟨i, hi⟩ else .inr (color i)
  let Q := Set.range q
  let π : V → Q := fun i => ⟨q i, i, rfl⟩
  let a : Q → ℝ := fun z => match z.val with
    | .inl _ => 1
    | .inr _ => 0
  have hπ_surj : Function.Surjective π := by
    rintro ⟨z, i, hi⟩
    refine ⟨i, ?_⟩
    apply Subtype.ext
    exact hi
  have hπ_eq (i j : V) (hij : π i = π j) : q i = q j :=
    congrArg Subtype.val hij
  have hpaid (i : V) : a (π i) = if i ∈ S then (1 : ℝ) else 0 := by
    by_cases hi : i ∈ S <;> simp [a, π, q, hi]
  have hdistinct (i j : V) (hij : π i = π j) (hne : i ≠ j) : a (π i) = 0 := by
    by_cases hi : i ∈ S
    · have hq := hπ_eq i j hij
      by_cases hj : j ∈ S
      · simp only [q, dif_pos hi, dif_pos hj, Sum.inl.injEq, Subtype.mk.injEq] at hq
        exact (hne hq).elim
      · simp only [q, dif_pos hi, dif_neg hj] at hq
        exact Sum.noConfusion hq
    · simp [hpaid, hi]
  have hcost (i j : V) (hij : π i = π j) : c i j = 0 := by
    by_cases heq : i = j
    · subst j
      exact hdiag i
    have hi : i ∉ S := by
      intro hi
      have := hdistinct i j hij heq
      rw [hpaid, if_pos hi] at this
      norm_num at this
    have hj : j ∉ S := by
      intro hj
      have hq := hπ_eq i j hij
      simp only [q, dif_neg hi, dif_pos hj] at hq
      exact Sum.noConfusion hq
    have hq := hπ_eq i j hij
    simp only [q, dif_neg hi, dif_neg hj, Sum.inr.injEq] at hq
    exact hzero_same_color i j hi hj hq
  have hcard : Fintype.card Q ≤ S.card + 2 := by
    let ι : Q → Sum ↥S Bool := fun z => z.val
    have hι : Function.Injective ι := fun _ _ h => Subtype.ext h
    have hle := Fintype.card_le_of_injective ι hι
    simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool] using hle
  exact ⟨Q, inferInstance, π, a, hπ_surj, hcost, hpaid, hdistinct, hcard⟩


variable {E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem zero_classes {c : V → V → ℝ} (S : Finset V) (color : V → Bool)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    (hc : ∀ e, (g e).1 ∉ S → (g e).2 ∉ S → c (g e).1 (g e).2 ≤ 0)
    (hcolor : ∀ f : V → Bool,
      (∀ e, (g e).1 ∉ S → (g e).2 ∉ S → f (g e).1 = f (g e).2) →
      ∀ i j, i ∉ S → j ∉ S → color i = color j → f i = f j) :
    ∀ i j, i ∉ S → j ∉ S → color i = color j → c i j = 0 := by
  intro i j hi hj hij
  have hedge (e : E) (hu : (g e).1 ∉ S) (hv : (g e).2 ∉ S) :
      c i (g e).1 = c i (g e).2 := by
    have hf := ct i (g e).2 (g e).1
    rw [cs (g e).2 (g e).1] at hf
    linarith only [hf,ct i (g e).1 (g e).2,hc e hu hv]
  have h := hcolor (fun v => decide (c i v = 0))
    (fun e hu hv => by simp only [hedge e hu hv]) i j hi hj hij
  simpa [cz] using h.symm


/-- The total degree on a prescribed vertex set costs at most eight thirds per vertex.
The subgraph on the other vertices can have up to two connected components. -/
theorem binary_vertex_walk [Nontrivial V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) (color : V → Bool)
    (hcolor : ∀ f : V → Bool,
      (∀ e, (g e).1 ∉ S → (g e).2 ∉ S → f (g e).1 = f (g e).2) →
      ∀ i j, i ∉ S → j ∉ S → color i = color j → f i = f j) :
    ∃ m : E → ℕ, Connected g (univ.filter fun e => 0 < m e) ∧
      (∀ v, Even (∑ e ∈ star g v, m e)) ∧
      3 * (∑ v ∈ S, ∑ e ∈ star g v, m e) ≤ 8 * S.card := by
  let p (i : V) : ℝ := if i ∈ S then 1 else 0
  have hp (i : V) : 0 ≤ p i := by unfold p; split <;> norm_num
  obtain ⟨r⟩ := (inferInstance : Nonempty V)
  have hall := connected_of_four_cuts hg.cuts
  obtain ⟨c,cs,cz,_,ct,hedge,hw⟩ := walk_metric g hall r
    (fun e => p (g e).1 + p (g e).2) (fun _ => add_nonneg (hp _) (hp _))
  have class_zero := zero_classes (g := g) S color cs cz ct
    (fun e hu hv => by simpa [p,hu,hv] using hedge e) hcolor
  obtain ⟨Q,_,pi,a,hpi,hzero,hpaid,hdis,hcard⟩ :=
    zero_component_partition c S color cz class_zero
  have hh (i j : V) : ∃ m : ℕ, 2 * graphPoint 4 g i j = (m : ℝ) := by
    refine ⟨∑ e, ((if i = (g e).1 ∧ j = (g e).2 then 1 else 0) +
      (if i = (g e).2 ∧ j = (g e).1 then 1 else 0)), ?_⟩
    simp only [graphPoint,edgeInd,Nat.cast_sum,Nat.cast_add,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat]
    ring
  have ht : ∃ l, IsTour r l ∧ 3 * pathCost c r l r ≤ 8 * S.card := by
    rcases subsingleton_or_nontrivial Q with hq|hq
    · obtain ⟨l,ht,hshift⟩ := price_shift_tour (hg.feasible hl) hh r
      have h := hshift c cs cz ct (fun _ => 0) 0 le_rfl (fun _ => le_rfl)
        (fun i j _ => by rw [hzero i j (Subsingleton.elim _ _)]; norm_num)
      refine ⟨l,ht,?_⟩
      simp only [mul_zero,add_zero,sum_const_zero] at h
      exact h.trans (by positivity)
    · obtain ⟨l,ht,hbound⟩ := quotient_tour (hg.feasible hl) hh hpi r
      have ha (u : Q) : 0 ≤ a u ∧ a u ≤ 1 := by
        obtain ⟨i,rfl⟩ := hpi u
        rw [hpaid]
        split <;> norm_num
      have hc (i j : V) (hij : 0 < graphPoint 4 g i j) :
          c i j ≤ a (pi i) + a (pi j) := by
        rw [hpaid,hpaid]
        change c i j ≤ p i + p j
        refine le_of_not_gt fun hbad => hij.ne' ?_
        unfold graphPoint
        rw [sum_eq_zero,mul_zero]
        intro e _
        have h₁ : ¬ (i = (g e).1 ∧ j = (g e).2) := by
          rintro ⟨rfl,rfl⟩
          exact not_lt_of_ge (hedge e) hbad
        have h₂ : ¬ (i = (g e).2 ∧ j = (g e).1) := by
          rintro ⟨rfl,rfl⟩
          rw [cs,add_comm] at hbad
          exact not_lt_of_ge (hedge e) hbad
        simp [edgeInd,h₁,h₂]
      have h := hbound c cs cz ct hzero a 1 (by norm_num)
        (fun i => (ha i).1) (fun i => (ha i).2) hdis hc
      have hs : (∑ i, a (pi i)) = (S.card : ℝ) := by
        simp_rw [hpaid,← sum_filter]
        simp
      have hn : (Fintype.card Q : ℝ) ≤ S.card + 2 := by exact_mod_cast hcard
      exact ⟨l,ht,by linarith only [hs,hn,h]⟩
  obtain ⟨l,htour,hcost⟩ := ht
  obtain ⟨m,hm,he,hv⟩ := hw l htour
  refine ⟨m,hm,he,?_⟩
  rw [price_visits hl m p] at hv
  simp only [p,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter] at hv
  have h : 3 * (∑ v ∈ S, ((∑ e ∈ star g v, m e : ℕ) : ℝ)) ≤ 8 * S.card := by
    linarith only [hv,hcost]
  exact_mod_cast h

#print axioms binary_vertex_walk


theorem binary_price_total (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (S : Finset V) :
    let p (i : V) : ℝ := if i ∈ S then 1 else 0
    let w (e : E) := p (g e).1 + p (g e).2
    ∑ e, w e = 4 * (S.card : ℝ) := by
  intro p w
  have h := price_visits hl (fun _ => 1) p
  simp only [Nat.cast_one,one_mul,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,hg.degree] at h
  rw [show ∑ e, w e = _ from h,← mul_sum]
  simp [p,← sum_filter]

theorem visits_of_set_price (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) {X F : Finset E} (he : EvenState g X) (htree : Connected g (X ∪ F))
    {d : ℕ} (hcost :
      let p (i : V) : ℝ := if i ∈ S then 1 else 0
      let w (e : E) := p (g e).1 + p (g e).2
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2*d/3 ≤ 2 * ∑ e, w e) :
    ∃ m : E → ℕ, Connected g (univ.filter fun e => 0 < m e) ∧
      (∀ v, Even (∑ e ∈ star g v, m e)) ∧
      9 * (∑ v ∈ S, ∑ e ∈ star g v, m e) + 2*d ≤ 24 * S.card := by
  let p (i : V) : ℝ := if i ∈ S then 1 else 0
  let w (e : E) := p (g e).1 + p (g e).2
  change 3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2*d/3 ≤ 2 * ∑ e, w e at hcost
  obtain ⟨m,hm,heven,hmult⟩ := walk_multiplicities he htree
  refine ⟨m,hm,heven,?_⟩
  have total : ∑ e, w e = 4 * (S.card : ℝ) := binary_price_total hg hl S
  rw [← hmult w,total] at hcost
  unfold w at hcost
  rw [price_visits hl m p] at hcost
  simp only [p,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter] at hcost
  have h : 9 * (∑ v ∈ S, ((∑ e ∈ star g v, m e : ℕ) : ℝ)) + 2*d ≤ 24 * S.card := by
    linarith only [hcost]
  exact_mod_cast h

/-- Keep all edges with at least one end outside S, all parallel pairs and at most
one more edge. If these edges connect the graph, the walk has mean degree at most
eight thirds on S. -/
theorem spanning_vertex_walk (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) (R : Finset E) (hR : R.card ≤ 1)
    (hpaid : ∀ e ∈ R, (g e).1 ∈ S ∧ (g e).2 ∈ S)
    (ha : Connected g (univ.filter fun e =>
      (g e).1 ∉ S ∨ (g e).2 ∉ S ∨
        (∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)) ∨ e ∈ R)) :
    ∃ m : E → ℕ, Connected g (univ.filter fun e => 0 < m e) ∧
      (∀ v, Even (∑ e ∈ star g v, m e)) ∧
      3 * (∑ v ∈ S, ∑ e ∈ star g v, m e) ≤ 8 * S.card := by
  let p (i : V) : ℝ := if i ∈ S then 1 else 0
  let w (e : E) := p (g e).1 + p (g e).2
  let A := univ.filter fun e =>
    (g e).1 ∉ S ∨ (g e).2 ∉ S ∨
      (∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)) ∨ e ∈ R
  let z (e : E) : ℝ := if e ∈ R then 2 else 0
  have hw (e : E) : 0 ≤ w e := by
    unfold w p
    split_ifs <;> norm_num
  have hz0 (e : E) : 0 ≤ z e := by
    unfold z
    split <;> norm_num
  have hinside (e : E) (he : e ∈ A) :
      4 * w e ≤ z e ∨
        (1 ≤ w e + z e ∧ (2 * w e ≤ 2 * 1 + z e ∨
          ∃ d ∈ A, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap))) := by
    have hn := hz0 e
    have hmem := (mem_filter.mp he).2
    by_cases h : (g e).1 ∈ S ∧ (g e).2 ∈ S
    · have hw2 : w e = 2 := by norm_num [w,p,h.1,h.2]
      rw [hw2]
      refine Or.inr ⟨by linarith only [hn],?_⟩
      simp only [h.1,h.2,not_true_eq_false,false_or] at hmem
      rcases hmem with ⟨d,hde,hd⟩|heR
      · refine Or.inr ⟨d,mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr (Or.inl ?_))⟩,hde,hd⟩
        refine ⟨e,hde.symm,?_⟩
        rcases hd with hd|hd
        · exact Or.inl hd.symm
        exact Or.inr (by rw [hd,Prod.swap_swap])
      exact Or.inl (by norm_num [z,heR])
    have h01 : w e = 0 ∨ w e = 1 := by
      unfold w p
      split_ifs <;> norm_num
      exact h ⟨by assumption,by assumption⟩
    rcases h01 with h0|h1
    · exact Or.inl (by rw [h0,mul_zero]; exact hn)
    rw [h1]
    exact Or.inr ⟨by linarith only [hn],Or.inl (by linarith only [hn])⟩
  have hout (e : E) (he : e ∉ A) : 2 * (1 : ℝ) ≤ w e + z e := by
    simp only [A,mem_filter,mem_univ,true_and,not_or,not_not] at he
    norm_num [w,p,z,he.1,he.2.1,he.2.2.2]
  have hsumz : ∑ e, z e = 2 * (R.card : ℝ) := by
    simp [z,← sum_filter]
    ring
  have ht : 2 * (R.card : ℝ) ≤ 2 * (1 : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 hR
  have hr : 2 * (R.card : ℝ) = 0 ∨ ∃ e, (1 : ℝ) ≤ w e := by
    by_cases hzero : R.card = 0
    · left
      simp [hzero]
    · right
      obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero hzero)
      refine ⟨e,?_⟩
      have hp := hpaid e he
      norm_num [w,p,hp.1,hp.2]
  obtain ⟨X,F,he,htree,hcost⟩ := four_price_walk hg.cuts A ha w z
    (b := 1) (t := 2 * (R.card : ℝ)) (by norm_num) hw (fun e _ => hz0 e) ht hr hinside hout
  have h := visits_of_set_price hg hl S he htree (d := 0) (by
    change 3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2*((0:ℕ):ℝ)/3 ≤ 2 * ∑ e, w e
    rw [Nat.cast_zero]
    linarith only [hcost,hsumz])
  obtain ⟨m,hm,heven,hle⟩ := h
  exact ⟨m,hm,heven,by omega⟩

#print axioms spanning_vertex_walk


omit [Fintype V] [DecidableEq E] in
theorem free_star (S : Finset V) {v : V} (hv : v ∉ S) :
    star g v ⊆ univ.filter fun e => (g e).1 ∉ S ∨ (g e).2 ∉ S := by
  intro e he
  by_contra h
  simp only [mem_filter,mem_univ,true_and,not_or,not_not] at h
  have h1 : (g e).1 ≠ v := fun hv' => hv (hv' ▸ h.1)
  have h2 : (g e).2 ≠ v := fun hv' => hv (hv' ▸ h.2)
  simp [star,h1,h2] at he

/-- The edges at the free vertices can have any number of components.
Four edges inside S per new connection suffice, with three units of reserve. -/
theorem rank_vertex_walk (hn : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (S : Finset V) (hcover : ∀ e, (g e).1 ∈ S ∨ (g e).2 ∈ S)
    (r : V) (hr : r ∉ S) {d : ℕ}
    (hrank : ∀ f : V → V, (∀ e, (g e).1 ∉ S ∨ (g e).2 ∉ S →
      f (g e).1 = f (g e).2) →
      4 * ((univ.image f).card - 1) + d ≤
        (univ.filter fun e => (g e).1 ∈ S ∧ (g e).2 ∈ S).card + 3) :
    ∃ m : E → ℕ, Connected g (univ.filter fun e => 0 < m e) ∧
      (∀ v, Even (∑ e ∈ star g v, m e)) ∧
      9 * (∑ v ∈ S, ∑ e ∈ star g v, m e) + 2*d ≤ 24 * S.card := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let p (i : V) : ℝ := if i ∈ S then 1 else 0
  let w (e : E) := p (g e).1 + p (g e).2
  let P := univ.filter fun e => (g e).1 ∉ S ∨ (g e).2 ∉ S
  have hstar : star g r ⊆ P := free_star S hr
  have hprice (e : E) : w e = if e ∈ P then 1 else 2 := by
    have hc := hcover e
    simp only [w,p,P,mem_filter,mem_univ,true_and]
    split_ifs <;> first | norm_num1; done | tauto
  have hpaid : PaidWalks g w (2 * d * 1 / 3) := by
    refine rank_price_walk hn hg hl h6 P r hstar w (by norm_num : (0:ℝ) ≤ 1)
      (fun e he => by simp [hprice,he]) ?_ (fun e he => by simp [hprice,he])
      (.inr fun e he => by simp [hprice,he]) ?_
    · intro v
      have h : ∀ e, ¬w e < 1 := fun e => by rw [hprice]; split <;> norm_num
      simp [h]
    · intro f hf
      have hi : Pᶜ = univ.filter fun e => (g e).1 ∈ S ∧ (g e).2 ∈ S := by
        ext e; simp [P]
      rw [hi]
      exact hrank f (fun e he => hf e (mem_filter.mpr ⟨mem_univ _,he⟩))
  obtain ⟨X,F,_,he,ht,hcost⟩ := hpaid (fun _ => 0) (fun _ => le_rfl)
  simp only [zero_mul,sum_const_zero,add_zero,mul_one] at hcost
  exact visits_of_set_price hg hl S he ht hcost

#print axioms rank_vertex_walk

end
end RailBridge.Paired
