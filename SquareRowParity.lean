import SquareUnitDegree

/-!
# Parity of square rows

Unit-edge components contain an even number of square corners.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {x : V → V → ℝ} {a : I → Bool}

def delta (v : I × Bool × Bool → V) (a : I → Bool)
    (f : V → Bool) (i : I) (s : Bool) : Bool :=
  f (tip v a i s false) ^^ f (tip v a i s true)

private def unitEdge (x : V → V → ℝ) (u w : V) : ℕ :=
  if 1 ≤ x u w then 1 else 0

omit [Fintype V] in
theorem internal_even (e : V → V → ℕ)
    (hs : ∀ u w, e u w = e w u) (hd : ∀ u, e u u = 0) (S : Finset V) :
    Even (∑ u ∈ S, ∑ w ∈ S, e u w) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
      have hrev : (∑ w ∈ S, e w u) = ∑ w ∈ S, e u w :=
        sum_congr rfl fun w _ => hs w u
      simp only [sum_insert hu, hd, zero_add]
      rw [sum_add_distrib, hrev, Nat.even_add, Nat.even_add]
      tauto

omit [DecidableEq I] in
private theorem Point.corner_even (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (d : V → Bool) (hd : ∀ u w, 1 ≤ x u w → d u = d w) :
    Even (∑ i, ∑ p : Bool × Bool, bit (d (v (i, p)))) := by
  classical
  let S := univ.filter fun u => d u = true
  let e := unitEdge x
  have hes (u w : V) : e u w = e w u := by
    unfold e unitEdge
    rw [h.feasible.symm]
  have he0 (u : V) : e u u = 0 := by
    unfold e unitEdge
    rw [h.feasible.diag_zero]
    simp
  have hrow (u : V) (hu : u ∈ S) :
      (∑ w ∈ S, e u w) = (univ.filter fun w => 1 ≤ x u w).card := by
    have hall : (∑ w ∈ S, e u w) = ∑ w, e u w := by
      rw [← sum_subset (subset_univ S)]
      intro w _ hw
      have hdu : d u = true := (mem_filter.mp hu).2
      unfold e unitEdge
      by_cases he : 1 ≤ x u w
      · have hdw := hd u w he
        exfalso
        apply hw
        exact mem_filter.mpr ⟨mem_univ _, hdw ▸ hdu⟩
      · simp [he]
    rw [hall]
    simp [e, unitEdge]
  have heven : Even (∑ u ∈ S, (univ.filter fun w => 1 ≤ x u w).card) := by
    rw [← sum_congr rfl hrow]
    exact internal_even e hes he0 S
  let C := univ.filter fun q : I × Bool × Bool => d (v q) = true
  have himage : C.image v = S.filter fun u => u ∈ Set.range v := by
    ext u
    constructor
    · intro hu
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩,
        Set.mem_range_self q⟩
    intro hu
    obtain ⟨huS,⟨q,hq⟩⟩ := mem_filter.mp hu
    subst u
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp huS).2⟩,rfl⟩
  have hcard : C.card = (S.filter fun u => u ∈ Set.range v).card := by
    rw [← himage, card_image_of_injective _ h.injective]
  have hdegree :
      (∑ u ∈ S, (univ.filter fun w => 1 ≤ x u w).card) + C.card = 2 * S.card := by
    rw [hcard, Finset.card_filter, ← sum_add_distrib]
    calc
      (∑ u ∈ S, ((univ.filter fun w => 1 ≤ x u w).card +
          if u ∈ Set.range v then 1 else 0)) = ∑ _u ∈ S, 2 := by
        apply sum_congr rfl
        intro u _
        rw [h.unit_degree hn]
        split <;> rfl
      _ = 2 * S.card := by simp [mul_comm]
  have hC : Even C.card := by
    have htotal : Even ((∑ u ∈ S, (univ.filter fun w => 1 ≤ x u w).card) + C.card) := by
      rw [hdegree]
      exact even_two_mul _
    exact (Nat.even_add.mp htotal).mp heven
  have hsum : (∑ i, ∑ p : Bool × Bool, bit (d (v (i, p)))) = C.card := by
    symm
    unfold C
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp [bit]
  rw [hsum]
  exact hC

omit [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem sum_tip (d : V → ℕ) :
    (∑ i, ∑ p : Bool × Bool, d (v (i, p))) =
      ∑ i, ∑ s : Bool, ∑ b : Bool, d (tip v a i s b) := by
  apply sum_congr rfl
  intro i _
  cases ha : a i
  · simp [tip, corner, ha, Fintype.sum_prod_type, Fintype.sum_bool]
  · simp [tip, corner, ha, Fintype.sum_prod_type, Fintype.sum_bool]
    omega

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem Rows.tip_same {g : V → Bool} (hg : Rows v x a g) (i : I) (s : Bool) :
    g (tip v a i s false) = g (tip v a i s true) := by
  apply hg.2 i (corner (a i) s false) (corner (a i) s true)
  cases ha : a i <;> cases s <;> simp [corner, axis, ha]

omit [DecidableEq I] in
theorem Point.row_even (h : Point v x) (hn : 3 ≤ Fintype.card V)
    {f g : V → Bool} (hg : Rows v x a g)
    (hf : ∀ u w, 1 ≤ x u w → f u = f w) :
    Even (∑ i, ∑ s : Bool,
      if g (tip v a i s false) then
        bit (f (tip v a i s false) ^^ f (tip v a i s true)) else 0) := by
  let d := fun u => g u && f u
  have hd (u w : V) (huw : 1 ≤ x u w) : d u = d w := by
    unfold d
    rw [hg.1 u w (.inl huw), hf u w huw]
  have hc := h.corner_even hn d hd
  rw [sum_tip (a := a) (fun u => bit (d u))] at hc
  let q := fun i s b => bit (d (tip v a i s b))
  let z := fun i s =>
    if g (tip v a i s false) then
      bit (f (tip v a i s false) ^^ f (tip v a i s true)) else 0
  have hlocal (i : I) (s : Bool) : Even (q i s false + q i s true + z i s) := by
    have hgs := hg.tip_same i s
    cases hg₀ : g (tip v a i s false) <;>
      cases hg₁ : g (tip v a i s true) <;>
      cases hf₀ : f (tip v a i s false) <;>
      cases hf₁ : f (tip v a i s true) <;> simp_all [q, z, d, bit]
  have hall : Even (∑ i, ∑ s : Bool, (q i s false + q i s true + z i s)) := by
    apply Finset.even_sum
    intro i _
    apply Finset.even_sum
    intro s _
    exact hlocal i s
  have heq : (∑ i, ∑ s : Bool, (q i s false + q i s true + z i s)) =
      (∑ i, ∑ s : Bool, ∑ b : Bool, q i s b) + ∑ i, ∑ s : Bool, z i s := by
    simp only [Fintype.sum_bool, sum_add_distrib]
    ring
  rw [heq, Nat.even_add] at hall
  exact hall.mp hc

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem sum_square_tip (d : V → ℕ) (i : I) :
    (∑ p : Bool × Bool, d (v (i, p))) =
      ∑ s : Bool, ∑ b : Bool, d (tip v a i s b) := by
  cases ha : a i
  · simp [tip, corner, ha, Fintype.sum_prod_type, Fintype.sum_bool]
  · simp [tip, corner, ha, Fintype.sum_prod_type, Fintype.sum_bool]
    omega

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem State.tip_count {D : V → Bool} {M : I → Bool}
    (st : State v x a D M) (i : I) (s : Bool) :
    bit (D (tip v a i s false)) + bit (D (tip v a i s true)) = bit (!M i) := by
  have hc := st.count i s
  cases hm : M i
  · simpa [hm, bit, Nat.add_assoc] using hc
  · simpa [hm, bit, Nat.add_assoc] using hc

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem Rows.constant_of_not_split {f : V → Bool} (hr : Rows v x a f) (i : I)
    (hi : ¬ view v f i (false, false) ≠ view v f i (true, true))
    (p : Bool × Bool) : view v f i p = view v f i (false, false) := by
  have hd : view v f i (false, false) = view v f i (true, true) := not_ne_iff.mp hi
  cases ha : a i
  · have h0 := hr.2 i (false, false) (false, true) (by simp [axis, ha])
    have h1 := hr.2 i (true, false) (true, true) (by simp [axis, ha])
    rcases p with ⟨p₁, p₂⟩
    cases p₁ <;> cases p₂
    · rfl
    · exact h0.symm
    · exact h1.trans hd.symm
    · exact hd.symm
  · have h0 := hr.2 i (false, false) (true, false) (by simp [axis, ha])
    have h1 := hr.2 i (false, true) (true, true) (by simp [axis, ha])
    rcases p with ⟨p₁, p₂⟩
    cases p₁ <;> cases p₂
    · rfl
    · exact h1.trans hd.symm
    · exact h0.symm
    · exact hd.symm

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem State.constant_count_even {D : V → Bool} {M : I → Bool}
    (st : State v x a D M) {f : V → Bool} (hr : Rows v x a f) (i : I)
    (hi : ¬ view v f i (false, false) ≠ view v f i (true, true)) :
    Even (∑ p : Bool × Bool, bit (D (v (i, p)) && f (v (i, p)))) := by
  have hc (p) := hr.constant_of_not_split i hi p
  rw [sum_square_tip (a := a) (fun u => bit (D u && f u)) i]
  have hf (s b : Bool) : f (tip v a i s b) = f (v (i, false, false)) := by
    exact hc (corner (a i) s b)
  cases hval : f (v (i, false, false))
  · simp [hf, hval, bit]
  · have h0 := st.tip_count i false
    have h1 := st.tip_count i true
    simp only [Fintype.sum_bool, hf, hval, Bool.and_true]
    exact ⟨bit (!M i), by omega⟩

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem State.split_count {D : V → Bool} {M : I → Bool}
    (st : State v x a D M) {f : V → Bool} (hr : Rows v x a f) (i : I)
    (hi : view v f i (false, false) ≠ view v f i (true, true)) :
    (∑ p : Bool × Bool, bit (D (v (i, p)) && f (v (i, p)))) = bit (!M i) := by
  obtain ⟨t,ht⟩ := hr.along hi
  rw [sum_square_tip (a := a) (fun u => bit (D u && f u)) i]
  have hf (s b : Bool) : f (tip v a i s b) = (s ^^ t) := by
    change view v f i (corner (a i) s b) = _
    rw [ht]
    cases ha : a i <;> cases s <;> cases b <;> simp [axis, corner, ha]
  have h0 := st.tip_count i false
  have h1 := st.tip_count i true
  have hfalse : bit false = 0 := rfl
  cases t
  · simpa [hf, Fintype.sum_bool, hfalse, Nat.add_comm] using h1
  · simpa [hf, Fintype.sum_bool, hfalse, Nat.add_comm] using h0

theorem State.series_equal {D : V → Bool} {M : I → Bool}
    (st : State v x a D M) (h : Point v x) (hn : 3 ≤ Fintype.card V)
    {i j : I} (hs : Series v x a i j) : M i = M j := by
  obtain ⟨hij,f,hr,hset⟩ := hs
  let d := fun u => D u && f u
  have hd (u w : V) (huw : 1 ≤ x u w) : d u = d w := by
    unfold d
    rw [st.unit u w huw, hr.1 u w (.inl huw)]
  have htotal := h.corner_even hn d hd
  let q := fun k => ∑ p : Bool × Bool, bit (d (v (k, p)))
  change Even (∑ k, q k) at htotal
  have hsplit (k : I) :
      view v f k (false, false) ≠ view v f k (true, true) ↔ k = i ∨ k = j := by
    have hk := congrArg (fun S : Finset I => k ∈ S) hset
    simpa [hij] using hk
  have hqi : q i = bit (!M i) := by
    apply st.split_count hr i
    exact (hsplit i).mpr (Or.inl rfl)
  have hqj : q j = bit (!M j) := by
    apply st.split_count hr j
    exact (hsplit j).mpr (Or.inr rfl)
  let R := (univ.erase i).erase j
  have hrest : Even (∑ k ∈ R, q k) := by
    apply Finset.even_sum
    intro k hk
    apply st.constant_count_even hr k
    intro hchange
    have hk' := (hsplit k).mp hchange
    have hkj : k ≠ j := (mem_erase.mp hk).1
    have hki : k ≠ i := by
      intro he
      subst k
      exact (mem_erase.mp (mem_erase.mp hk).2).1 rfl
    exact hk'.elim hki hkj
  have hjmem : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have hsumj := sum_erase_add (univ.erase i) q hjmem
  have hsumi := sum_erase_add univ q (mem_univ i)
  have hdecomp : (∑ k, q k) = (q i + q j) + ∑ k ∈ R, q k := by
    change (∑ k ∈ univ, q k) = _
    rw [← hsumi, ← hsumj]
    unfold R
    omega
  rw [hdecomp, Nat.even_add] at htotal
  have hp : Even (q i + q j) := htotal.mpr hrest
  rw [hqi, hqj] at hp
  cases hi : M i <;> cases hj : M j <;> simp [hi, hj, bit] at hp ⊢

#print axioms Point.row_even
#print axioms State.series_equal

end
end SquareAxes
