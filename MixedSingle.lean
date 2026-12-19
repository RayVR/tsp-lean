import MixedCities
import MixedBitLaw
import MixedSeries
import MixedColors
import SquareRowParity

/-!
# Parity on a mixed shore

The unit edges give the parity of the row scores.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} {a : I → Bool} {D f : V → Bool} {M : I → Bool}

private def unitEdge (x : V → V → ℝ) (u w : V) : ℕ :=
  if 1 ≤ x u w then 1 else 0

omit [Fintype I] [DecidableEq I] [Fintype T] in
private theorem unitEdge_symm (h : Mixed v t x) (u w : V) :
    unitEdge x u w = unitEdge x w u := by
  unfold unitEdge
  rw [h.feasible.symm]

omit [Fintype I] [DecidableEq I] [Fintype T] in
private theorem unitEdge_diag (h : Mixed v t x) (u : V) : unitEdge x u u = 0 := by
  unfold unitEdge
  rw [h.feasible.diag_zero]
  simp

omit [DecidableEq V] in
private theorem unitEdge_sum (u : V) :
    (∑ w, unitEdge x u w) = (univ.filter fun w => 1 ≤ x u w).card := by
  simp [unitEdge]

omit [Fintype I] [DecidableEq I] [Fintype T] in
private theorem Mixed.unit_incidence_even (h : Mixed v t x) (q : V → Bool)
    (hq : ∀ u w, 1 ≤ x u w → q u = q w) :
    Even (∑ u, (univ.filter fun w => 1 ≤ x u w).card * bit (q u)) := by
  let S := univ.filter fun u => q u = true
  have hrow (u : V) (hu : u ∈ S) :
      (∑ w ∈ S, unitEdge x u w) = (univ.filter fun w => 1 ≤ x u w).card := by
    rw [← unitEdge_sum (x := x) u]
    apply sum_subset (subset_univ S)
    intro w _ hw
    have hqu : q u = true := (mem_filter.mp hu).2
    unfold unitEdge
    by_cases he : 1 ≤ x u w
    · exfalso
      apply hw
      exact mem_filter.mpr ⟨mem_univ _,(hq u w he).symm.trans hqu⟩
    simp [he]
  have heven : Even (∑ u ∈ S, (univ.filter fun w => 1 ≤ x u w).card) := by
    rw [← sum_congr rfl hrow]
    exact internal_even (unitEdge x) (unitEdge_symm h) (unitEdge_diag h) S
  have heq : (∑ u, (univ.filter fun w => 1 ≤ x u w).card * bit (q u)) =
      ∑ u ∈ S, (univ.filter fun w => 1 ≤ x u w).card := by
    calc
      _ = ∑ u, if q u = true then (univ.filter fun w => 1 ≤ x u w).card else 0 := by
        apply sum_congr rfl
        intro u _
        cases hu : q u <;> simp [hu,bit]
      _ = _ := by
        simpa [S] using (sum_filter (s := univ) (fun u => q u = true)
          (fun u => (univ.filter fun w => 1 ≤ x u w).card)).symm
  rw [heq]
  exact heven

omit [Fintype I] [DecidableEq I] [Fintype T] [Fintype V] [DecidableEq V] in
private theorem sum_square_tip (d : V → ℕ) (i : I) :
    (∑ p : Bool × Bool, d (v (i,p))) = ∑ s : Bool, ∑ b : Bool, d (tip v a i s b) := by
  cases ha : a i
  · simp [tip,corner,ha,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [tip,corner,ha,Fintype.sum_prod_type,Fintype.sum_bool]
  omega

omit [Fintype I] [DecidableEq I] [Fintype T] [Fintype V] [DecidableEq V] in
private theorem Rows.tip_same {g : V → Bool} (hg : Rows v x a g) (i : I) (s : Bool) :
    g (tip v a i s false) = g (tip v a i s true) := by
  apply hg.2 i (corner (a i) s false) (corner (a i) s true)
  cases ha : a i <;> cases s <;> simp [corner,axis,ha]

omit [Fintype I] [DecidableEq I] [Fintype T] in
theorem Mixed.triangle_link (h : Mixed v t x) (i : T) {p q : Fin 3}
    (hpq : p ≠ q) : Link v x (t (i,p)) (t (i,q)) := by
  right
  refine ⟨by rw [h.tri i p q hpq]; norm_num,?_⟩
  intro j r
  rintro (⟨ha,_⟩ | ⟨ha,_⟩)
  · exact h.apart (j,r) (i,p) ha.symm
  exact h.apart (j,r) (i,q) ha.symm

omit [Fintype I] [DecidableEq I] in
private theorem State.triangle_even (st : State v x a D M) (h : Mixed v t x)
    {f g : V → Bool}
    (hf : ∀ u w, Link v x u w → (1 ≤ x u w ∨ (D u = false ∧ D w = false)) → f u = f w)
    (hg : ∀ i p q, g (t (i,p)) = g (t (i,q))) (i : T) :
    Even (∑ p : Fin 3, bit (!D (t (i,p)) && f (t (i,p)) && g (t (i,p)))) := by
  have ht := st.tri h i
  rw [Fin.sum_univ_three] at ht ⊢
  have ha {p q : Fin 3} (hne : p ≠ q) (hp : D (t (i,p)) = false)
      (hq : D (t (i,q)) = false) : f (t (i,p)) = f (t (i,q)) :=
    hf _ _ (h.triangle_link i hne) (.inr ⟨hp,hq⟩)
  rw [hg i 1 0, hg i 2 0]
  cases hD0 : D (t (i,0)) <;> cases hD1 : D (t (i,1)) <;>
    cases hD2 : D (t (i,2)) <;> simp [hD0,hD1,hD2,bit] at ht
  · rw [ha (by decide) hD0 hD1]
    simp [bit]
  · rw [ha (by decide) hD0 hD2]
    simp [bit]
  · rw [ha (by decide) hD1 hD2]
    simp [bit]

omit [DecidableEq I] in
private theorem Mixed.square_total_even (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (st : State v x a D M) {f g : V → Bool}
    (hf : ∀ u w, Link v x u w → (1 ≤ x u w ∨ (D u = false ∧ D w = false)) → f u = f w)
    (hgunit : ∀ u w, 1 ≤ x u w → g u = g w)
    (hgtri : ∀ i p q, g (t (i,p)) = g (t (i,q))) :
    Even (∑ i, ∑ p : Bool × Bool, bit (!D (v (i,p)) && f (v (i,p)) && g (v (i,p)))) := by
  let q := fun u => !D u && f u && g u
  have hq (u w : V) (huw : 1 ≤ x u w) : q u = q w := by
    unfold q
    rw [st.unit u w huw,hf u w (.inl huw) (.inl huw),hgunit u w huw]
  have htotal := h.unit_incidence_even q hq
  have hsquare (p : I × Bool × Bool) :
      (univ.filter fun w => 1 ≤ x (v p) w).card = 1 := by
    rw [h.unit_degree hn]
    simp
  have htriangle (p : T × Fin 3) :
      (univ.filter fun w => 1 ≤ x (t p) w).card = 1 := by
    rw [h.unit_degree hn]
    simp
  have hrest (u : Rest v t) :
      (univ.filter fun w => 1 ≤ x u.1 w).card = 2 := by
    have hu := h.rest_deg hn u
    rw [show Fintype.card (UnitEnd x u.1) =
      (univ.filter fun w => 1 ≤ x u.1 w).card from Fintype.card_coe _] at hu
    exact hu
  change Even (∑ u, (univ.filter fun w => 1 ≤ x u w).card * bit (q u)) at htotal
  rw [h.sum_cities (fun u => (univ.filter fun w => 1 ≤ x u w).card * bit (q u))] at htotal
  simp_rw [hsquare,htriangle,hrest,one_mul] at htotal
  have htri : Even (∑ p : T × Fin 3, bit (q (t p))) := by
    rw [Fintype.sum_prod_type]
    apply even_sum
    intro i _
    exact st.triangle_even h hf hgtri i
  have hrem : Even (∑ u : Rest v t, 2 * bit (q u.1)) := by
    apply even_sum
    intro u _
    exact even_two_mul _
  have heq : (∑ p : I × Bool × Bool, bit (q (v p))) +
      (∑ p : T × Fin 3, bit (q (t p))) +
        ∑ r : Rest v t, 2 * bit (q r.1) =
      (∑ p : I × Bool × Bool, bit (q (v p))) +
        ((∑ p : T × Fin 3, bit (q (t p))) +
          ∑ r : Rest v t, 2 * bit (q r.1)) := by omega
  rw [heq,Nat.even_add] at htotal
  simpa [Fintype.sum_prod_type] using htotal.mpr (htri.add hrem)

omit [Fintype I] [DecidableEq I] [Fintype T] [Fintype V] [DecidableEq V] in
private theorem Rows.square_constant {g : V → Bool} (hr : Rows v x a g) (i : I)
    (hi : ¬ view v g i (false,false) ≠ view v g i (true,true)) (p : Bool × Bool) :
    view v g i p = view v g i (false,false) := by
  have hd : view v g i (false,false) = view v g i (true,true) := not_ne_iff.mp hi
  cases ha : a i
  · have h0 := hr.2 i (false,false) (false,true) (by simp [axis,ha])
    have h1 := hr.2 i (true,false) (true,true) (by simp [axis,ha])
    rcases p with ⟨p₁,p₂⟩
    cases p₁ <;> cases p₂
    · rfl
    · exact h0.symm
    · exact h1.trans hd.symm
    exact hd.symm
  have h0 := hr.2 i (false,false) (true,false) (by simp [axis,ha])
  have h1 := hr.2 i (false,true) (true,true) (by simp [axis,ha])
  rcases p with ⟨p₁,p₂⟩
  cases p₁ <;> cases p₂
  · rfl
  · exact h1.trans hd.symm
  · exact h0.symm
  exact hd.symm

omit [Fintype I] [DecidableEq I] [Fintype T] [Fintype V] [DecidableEq V] in
private theorem split_square_score {g : V → Bool} (hr : Rows v x a g) (i : I)
    (hs : view v g i (false,false) ≠ view v g i (true,true))
    (he : score v a D f i false = score v a D f i true) :
    (∑ p : Bool × Bool, bit (!D (v (i,p)) && f (v (i,p)) && g (v (i,p)))) =
      score v a D f i false := by
  obtain ⟨z,hz⟩ := hr.along hs
  rw [sum_square_tip (v := v) (a := a)
    (d := fun z => bit (!D z && f z && g z)) i]
  have hg (s b : Bool) : g (tip v a i s b) = (s ^^ z) := by
    change view v g i (corner (a i) s b) = _
    rw [hz]
    cases ha : a i <;> cases s <;> cases b <;> simp [axis,corner,ha]
  simp only [Fintype.sum_bool]
  simp only [score_eq_add] at he ⊢
  cases z <;> norm_num [hg,bit] at he ⊢
  all_goals omega

omit [Fintype I] [DecidableEq I] [Fintype T] [Fintype V] [DecidableEq V] in
private theorem constant_square_even {g : V → Bool} (hr : Rows v x a g) (i : I)
    (hs : ¬ view v g i (false,false) ≠ view v g i (true,true))
    (he : score v a D f i false = score v a D f i true) :
    Even (∑ p : Bool × Bool, bit (!D (v (i,p)) && f (v (i,p)) && g (v (i,p)))) := by
  rw [sum_square_tip (v := v) (a := a)
    (d := fun z => bit (!D z && f z && g z)) i]
  have hg (s b : Bool) : g (tip v a i s b) = g (v (i,false,false)) := by
    change view v g i (corner (a i) s b) = _
    exact hr.square_constant i hs _
  cases hh : g (v (i,false,false))
  · simp [hg,hh]
  have hsum : (∑ s : Bool, ∑ b : Bool,
      bit (!D (tip v a i s b) && f (tip v a i s b) && g (tip v a i s b))) =
      score v a D f i false + score v a D f i true := by
    simp only [Fintype.sum_bool]
    rw [score_eq_add,score_eq_add]
    norm_num [hg,hh,bit]
    omega
  rw [hsum,he]
  rw [← two_mul]
  exact even_two_mul _

theorem Mixed.series_score (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (st : State v x a D M)
    (hf : ∀ u w, Link v x u w → (1 ≤ x u w ∨ (D u = false ∧ D w = false)) → f u = f w)
    (he : ∀ i, score v a D f i false = score v a D f i true)
    {i j : I} (hs : Series v x a i j) :
    Even (score v a D f i false + score v a D f j false) := by
  obtain ⟨hij,g,hr,hset⟩ := hs
  have hgunit (u w : V) (huw : 1 ≤ x u w) : g u = g w := hr.1 u w (.inl huw)
  have hgtri (l : T) (p q : Fin 3) : g (t (l,p)) = g (t (l,q)) := by
    by_cases hpq : p = q
    · rw [hpq]
    exact hr.1 _ _ (h.triangle_link l hpq)
  have htotal := h.square_total_even hn st hf hgunit hgtri
  let Q := fun k => ∑ p : Bool × Bool,
    bit (!D (v (k,p)) && f (v (k,p)) && g (v (k,p)))
  change Even (∑ k, Q k) at htotal
  have hsplit (k : I) :
      view v g k (false,false) ≠ view v g k (true,true) ↔ k = i ∨ k = j := by
    have hk := congrArg (fun S : Finset I => k ∈ S) hset
    simpa [hij] using hk
  have hQi : Q i = score v a D f i false := by
    apply split_square_score hr i ((hsplit i).mpr (Or.inl rfl)) (he i)
  have hQj : Q j = score v a D f j false := by
    apply split_square_score hr j ((hsplit j).mpr (Or.inr rfl)) (he j)
  let K := (univ.erase i).erase j
  have hrest : Even (∑ k ∈ K, Q k) := by
    apply even_sum
    intro k hk
    apply constant_square_even hr k
    · intro hchange
      have hk' := (hsplit k).mp hchange
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hki : k ≠ i := by
        intro hki
        subst k
        exact (mem_erase.mp (mem_erase.mp hk).2).1 rfl
      exact hk'.elim hki hkj
    exact he k
  have hjmem : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hsumj := sum_erase_add (univ.erase i) Q hjmem
  have hsumi := sum_erase_add univ Q (mem_univ i)
  have hdecomp : (∑ k, Q k) = (Q i + Q j) + ∑ k ∈ K, Q k := by
    change (∑ k ∈ univ, Q k) = _
    rw [← hsumi,← hsumj]
    unfold K
    omega
  rw [hdecomp,Nat.even_add] at htotal
  rw [← hQi,← hQj]
  exact htotal.mpr hrest

omit [Fintype I] [DecidableEq I] [Fintype T] in
private theorem Mixed.unit_incidence_cross (h : Mixed v t x)
    (st : State v x a D M)
    (hf : ∀ z y, Link v x z y → (1 ≤ x z y ∨ (D z = false ∧ D y = false)) → f z = f y)
    {g : V → Bool} {u w : V} (huw : 1 ≤ x u w) (hgw : g u ≠ g w)
    (hone : ∀ z y, 1 ≤ x z y → g z ≠ g y →
      (z = u ∧ y = w) ∨ (z = w ∧ y = u)) :
    Even ((∑ z, (univ.filter fun y => 1 ≤ x z y).card *
      bit (!D z && f z && (g z == g u))) + bit (!D u && f u)) := by
  let q := fun z => !D z && f z && (g z == g u)
  let S := univ.filter fun z => D z = false ∧ f z = true ∧ g z = g u
  have hne : u ≠ w := fun he => hgw (he ▸ rfl)
  have hrow (z : V) (hz : z ∈ S) :
      (univ.filter fun y => 1 ≤ x z y).card =
        (∑ y ∈ S, unitEdge x z y) + if z = u then 1 else 0 := by
    rw [← unitEdge_sum (x := x) z,← sum_add_sum_compl S]
    congr 1
    by_cases hzu : z = u
    · subst z
      rw [sum_eq_single w]
      · simp [unitEdge,huw]
      · intro y hy hyw
        unfold unitEdge
        by_cases huy : 1 ≤ x u y
        · have huS := (mem_filter.mp hz).2
          have hyS : ¬ (D y = false ∧ f y = true ∧ g y = g u) := by
            simpa [S] using hy
          have hgy : g u ≠ g y := by
            intro heq
            have hD := st.unit u y huy
            have hF := hf u y (.inl huy) (.inl huy)
            apply hyS
            exact ⟨hD.symm.trans huS.1,hF.symm.trans huS.2.1,heq.symm⟩
          rcases hone u y huy hgy with hpair | hpair
          · exact (hyw hpair.2).elim
          exact (hne hpair.1).elim
        simp [huy]
      · intro hn
        apply (hn (mem_compl.mpr ?_)).elim
        intro hwS
        have hwg := (mem_filter.mp hwS).2.2.2
        exact hgw hwg.symm
    · rw [if_neg hzu]
      apply sum_eq_zero
      intro y hy
      unfold unitEdge
      by_cases hzy : 1 ≤ x z y
      · have hzS := (mem_filter.mp hz).2
        have hyS : ¬ (D y = false ∧ f y = true ∧ g y = g u) := by
          simpa [S] using hy
        have hgy : g z ≠ g y := by
          intro heq
          have hD := st.unit z y hzy
          have hF := hf z y (.inl hzy) (.inl hzy)
          apply hyS
          exact ⟨hD.symm.trans hzS.1,hF.symm.trans hzS.2.1,heq.symm.trans hzS.2.2⟩
        rcases hone z y hzy hgy with hpair | hpair
        · exact (hzu hpair.1).elim
        exact (hgw (hpair.1 ▸ hzS.2.2.symm)).elim
      simp [hzy]
  have hint : Even (∑ z ∈ S, ∑ y ∈ S, unitEdge x z y) :=
    internal_even (unitEdge x) (unitEdge_symm h) (unitEdge_diag h) S
  have hsum : (∑ z ∈ S, (univ.filter fun y => 1 ≤ x z y).card) =
      (∑ z ∈ S, ∑ y ∈ S, unitEdge x z y) + bit (!D u && f u) := by
    rw [sum_congr rfl hrow,sum_add_distrib]
    have hu : (∑ z ∈ S, if z = u then 1 else 0) = bit (!D u && f u) := by
      simp only [sum_ite_eq',mem_filter,mem_univ,true_and,S]
      cases hD : D u <;> cases hF : f u <;> simp [hD,hF,bit]
    rw [hu]
  have hall : (∑ z, (univ.filter fun y => 1 ≤ x z y).card * bit (q z)) =
      ∑ z ∈ S, (univ.filter fun y => 1 ≤ x z y).card := by
    calc
      _ = ∑ z, if z ∈ S then (univ.filter fun y => 1 ≤ x z y).card else 0 := by
        apply sum_congr rfl
        intro z _
        cases hD : D z <;> cases hF : f z <;> cases hgz : g z <;>
          cases hgu : g u <;> simp [S,q,hD,hF,hgz,hgu,bit]
      _ = _ := by
        simpa only [filter_univ_mem] using
          (sum_filter (s := univ) (fun z => z ∈ S)
            (fun z => (univ.filter fun y => 1 ≤ x z y).card)).symm
  change Even ((∑ z, (univ.filter fun y => 1 ≤ x z y).card * bit (q z)) +
    bit (!D u && f u))
  rw [hall,hsum]
  have := hint.add (even_two_mul (bit (!D u && f u)))
  simpa [two_mul,add_assoc] using this

omit [DecidableEq I] in
private theorem Mixed.square_total_cross (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (st : State v x a D M)
    (hf : ∀ z y, Link v x z y → (1 ≤ x z y ∨ (D z = false ∧ D y = false)) → f z = f y)
    {g : V → Bool} {u w : V} (huw : 1 ≤ x u w) (hgw : g u ≠ g w)
    (hone : ∀ z y, 1 ≤ x z y → g z ≠ g y →
      (z = u ∧ y = w) ∨ (z = w ∧ y = u))
    (hgtri : ∀ i p q, g (t (i,p)) = g (t (i,q))) :
    Even ((∑ i, ∑ p : Bool × Bool,
      bit (!D (v (i,p)) && f (v (i,p)) && (g (v (i,p)) == g u))) +
        bit (!D u && f u)) := by
  let q := fun z => !D z && f z && (g z == g u)
  have htotal := h.unit_incidence_cross st hf huw hgw hone
  have hsquare (p : I × Bool × Bool) :
      (univ.filter fun y => 1 ≤ x (v p) y).card = 1 := by
    rw [h.unit_degree hn]
    simp
  have htriangle (p : T × Fin 3) :
      (univ.filter fun y => 1 ≤ x (t p) y).card = 1 := by
    rw [h.unit_degree hn]
    simp
  have hrest (z : Rest v t) :
      (univ.filter fun y => 1 ≤ x z.1 y).card = 2 := by
    have hz := h.rest_deg hn z
    rw [show Fintype.card (UnitEnd x z.1) =
      (univ.filter fun y => 1 ≤ x z.1 y).card from Fintype.card_coe _] at hz
    exact hz
  change Even ((∑ z, (univ.filter fun y => 1 ≤ x z y).card * bit (q z)) +
    bit (!D u && f u)) at htotal
  rw [h.sum_cities (fun z => (univ.filter fun y => 1 ≤ x z y).card * bit (q z))] at htotal
  simp_rw [hsquare,htriangle,hrest,one_mul] at htotal
  have htri : Even (∑ p : T × Fin 3, bit (q (t p))) := by
    rw [Fintype.sum_prod_type]
    apply even_sum
    intro i _
    have hg' : ∀ (j : T) (p r : Fin 3),
        (g (t (j,p)) == g u) = (g (t (j,r)) == g u) := by
      intro j p r
      rw [hgtri j p r]
    simpa [q,Bool.and_assoc] using
      st.triangle_even (f := f) (g := fun z => g z == g u) h hf hg' i
  have hrem : Even (∑ z : Rest v t, 2 * bit (q z.1)) := by
    apply even_sum
    intro z _
    exact even_two_mul _
  have hother : Even ((∑ p : T × Fin 3, bit (q (t p))) +
      ∑ z : Rest v t, 2 * bit (q z.1)) := htri.add hrem
  have hleft : Even ((∑ x, bit (q (v x))) + bit (!D u && f u)) := by
    have heq : ((∑ p : I × Bool × Bool, bit (q (v p))) +
        (∑ p : T × Fin 3, bit (q (t p))) +
          ∑ r : Rest v t, 2 * bit (q r.1)) + bit (!D u && f u) =
        ((∑ p : I × Bool × Bool, bit (q (v p))) + bit (!D u && f u)) +
          ((∑ p : T × Fin 3, bit (q (t p))) +
            ∑ r : Rest v t, 2 * bit (q r.1)) := by omega
    rw [heq] at htotal
    exact (Nat.even_add.mp htotal).mpr hother
  simpa [Fintype.sum_prod_type] using hleft

omit [Fintype I] [DecidableEq I] [Fintype T] [Fintype V] [DecidableEq V] in
private theorem along_square_score {g : V → Bool} (i : I)
    (hg : Along (view v g i) (a i))
    (he : score v a D f i false = score v a D f i true) (c : Bool) :
    (∑ p : Bool × Bool, bit (!D (v (i,p)) && f (v (i,p)) &&
      (g (v (i,p)) == c))) = score v a D f i false := by
  obtain ⟨z,hz⟩ := hg
  rw [sum_square_tip (v := v) (a := a)
    (d := fun z => bit (!D z && f z && (g z == c))) i]
  have hv (s b : Bool) : g (tip v a i s b) = (s ^^ z) := by
    change view v g i (corner (a i) s b) = _
    rw [hz]
    cases ha : a i <;> cases s <;> cases b <;> simp [axis,corner,ha]
  simp only [Fintype.sum_bool]
  simp only [score_eq_add] at he ⊢
  cases z <;> cases c <;> norm_num [hv,bit] at he ⊢
  all_goals omega

omit [Fintype I] [DecidableEq I] [Fintype T] [Fintype V] [DecidableEq V] in
private theorem constant_square_cross_even {g : V → Bool} (i : I)
    (hg : ∀ p q, view v g i p = view v g i q)
    (he : score v a D f i false = score v a D f i true) (u : V) :
    Even (∑ p : Bool × Bool, bit (!D (v (i,p)) && f (v (i,p)) &&
      (g (v (i,p)) == g u))) := by
  rw [sum_square_tip (v := v) (a := a)
    (d := fun z => bit (!D z && f z && (g z == g u))) i]
  have hv (s b : Bool) : g (tip v a i s b) = g (v (i,false,false)) := by
    change view v g i (corner (a i) s b) = _
    exact hg _ _
  cases hh : (g (v (i,false,false)) == g u)
  · simp [hv,hh]
  have hsum : (∑ s : Bool, ∑ b : Bool,
      bit (!D (tip v a i s b) && f (tip v a i s b) &&
        (g (tip v a i s b) == g u))) =
      score v a D f i false + score v a D f i true := by
    simp only [Fintype.sum_bool]
    rw [score_eq_add,score_eq_add]
    norm_num [hv,hh,bit]
    omega
  rw [hsum,he]
  rw [← two_mul]
  exact even_two_mul _

theorem Mixed.terminal_score (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (st : State v x a D M)
    (hf : ∀ z y, Link v x z y → (1 ≤ x z y ∨ (D z = false ∧ D y = false)) → f z = f y)
    (he : ∀ i, score v a D f i false = score v a D f i true)
    {i : I} {g : V → Bool} {u w : V}
    (hgi : Along (view v g i) (a i))
    (hother : ∀ j, j ≠ i → ∀ p q, view v g j p = view v g j q)
    (hgtri : ∀ j p q, g (t (j,p)) = g (t (j,q)))
    (huw : 1 ≤ x u w) (hgw : g u ≠ g w)
    (hone : ∀ z y, 1 ≤ x z y → g z ≠ g y →
      (z = u ∧ y = w) ∨ (z = w ∧ y = u)) :
    Even (score v a D f i false + bit (!D u && f u)) := by
  have htotal := h.square_total_cross hn st hf huw hgw hone hgtri
  let Q := fun j => ∑ p : Bool × Bool,
    bit (!D (v (j,p)) && f (v (j,p)) && (g (v (j,p)) == g u))
  change Even ((∑ j, Q j) + bit (!D u && f u)) at htotal
  have hQi : Q i = score v a D f i false := by
    exact along_square_score (D := D) (f := f) i hgi (he i) (g u)
  let K := univ.erase i
  have hrest : Even (∑ j ∈ K, Q j) := by
    apply even_sum
    intro j hj
    apply constant_square_cross_even j (hother j (mem_erase.mp hj).1) (he j) u
  have hsumi := sum_erase_add univ Q (mem_univ i)
  have hdecomp : (∑ j, Q j) = Q i + ∑ j ∈ K, Q j := by
    change (∑ j ∈ univ, Q j) = _
    rw [← hsumi]
    unfold K
    omega
  rw [hdecomp] at htotal
  have heq : Q i + (∑ j ∈ K, Q j) + bit (!D u && f u) =
      (Q i + bit (!D u && f u)) + ∑ j ∈ K, Q j := by omega
  rw [heq,Nat.even_add] at htotal
  rw [← hQi]
  exact htotal.mpr hrest

omit [Fintype I] [DecidableEq I] [Fintype T] [Fintype V] [DecidableEq V] in
private theorem State.score_true (st : State v x a D M) (i : I) (s : Bool) :
    score v a D (fun _ => true) i s = 1 + bit (M i) := by
  have hc := st.count i s
  rw [score_eq_add]
  cases hm : M i <;>
    cases h0 : D (tip v a i s false) <;>
    cases h1 : D (tip v a i s true) <;> simp_all [bit]

/-- A series shore gives the two endpoint squares the same matching state. -/
theorem State.mixed_series_equal (st : State v x a D M) (h : Mixed v t x)
    (hn : 3 ≤ Fintype.card V) {i j : I} (hs : Series v x a i j) : M i = M j := by
  have hp := h.series_score hn st
    (f := fun _ => true) (fun _ _ _ _ => rfl)
    (fun k => by rw [st.score_true k false,st.score_true k true]) hs
  rw [st.score_true i false,st.score_true j false] at hp
  cases hi : M i <;> cases hj : M j <;> norm_num [hi,hj,bit] at hp ⊢
  all_goals rcases hp with ⟨q,hq⟩; omega

/-- The matching state on a terminal shore determines the state of its one unit edge. -/
theorem State.terminal_equal (st : State v x a D M) (h : Mixed v t x)
    (hn : 3 ≤ Fintype.card V) {i : I} {g : V → Bool} {u w : V}
    (hgi : Along (view v g i) (a i))
    (hother : ∀ j, j ≠ i → ∀ p q, view v g j p = view v g j q)
    (hgtri : ∀ j p q, g (t (j,p)) = g (t (j,q)))
    (huw : 1 ≤ x u w) (hgw : g u ≠ g w)
    (hone : ∀ z y, 1 ≤ x z y → g z ≠ g y →
      (z = u ∧ y = w) ∨ (z = w ∧ y = u)) : M i = D u := by
  have hp := h.terminal_score hn st
    (f := fun _ => true) (fun _ _ _ _ => rfl)
    (fun k => by rw [st.score_true k false,st.score_true k true])
    hgi hother hgtri huw hgw hone
  rw [st.score_true i false] at hp
  cases hm : M i <;> cases hd : D u <;> norm_num [hm,hd,bit] at hp ⊢
  all_goals rcases hp with ⟨q,hq⟩; omega

#print axioms Mixed.series_score
#print axioms Mixed.terminal_score
#print axioms State.mixed_series_equal
#print axioms State.terminal_equal

end
end SquareAxes
