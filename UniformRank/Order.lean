import GraphTrace
import PairLift

/-!
# Component counts from a vertex order

Count the last vertex of each component. Two later neighbors give a first bound.
A path through an earlier vertex can exclude a further candidate.
-/

namespace RailBridge.Paired

open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {p : I → ℝ} {x : I → E → Bool}

private def Maximal (o : V → ℕ) (f : V → V) (v : V) : Prop :=
  ∀ w, f w = f v → o w ≤ o v

private theorem image_card_le_maximal (o : V → ℕ) (f : V → V)
    [DecidablePred (Maximal o f)] :
    (univ.image f).card ≤ (univ.filter (Maximal o f)).card := by
  classical
  have himage : univ.image f = (univ.filter (Maximal o f)).image f := by
    ext q
    constructor
    · intro hq
      obtain ⟨v, _, rfl⟩ := mem_image.mp hq
      let S := univ.filter fun w ↦ f w = f v
      have hvS : v ∈ S := by simp [S]
      obtain ⟨w, hwS, hw⟩ := exists_max_image S o ⟨v, hvS⟩
      have hwf : f w = f v := (mem_filter.mp hwS).2
      refine mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, ?_⟩, hwf⟩
      intro z hz
      exact hw z (by simp [S, hz.trans hwf])
    · intro hq
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
      exact mem_image_of_mem f (mem_univ v)
  rw [himage]
  exact card_image_le

omit [Fintype V] in
private theorem ordered_edge_eq {o : V → ℕ} {a d : E} {s t u w : V}
    (ha : a ∈ star g s) (hat : a ∈ star g t) (hst : o s < o t)
    (hd : d ∈ star g u) (hdw : d ∈ star g w) (huw : o u < o w)
    (had : a = d) : s = u ∧ t = w := by
  subst d
  have hst' : s ≠ t := fun h ↦ (ne_of_lt hst) (congrArg o h)
  have huw' : u ≠ w := fun h ↦ (ne_of_lt huw) (congrArg o h)
  rcases star_inter_ends hst' (g := g) (mem_inter.mpr ⟨ha, hat⟩) with h | h <;>
    rcases star_inter_ends huw' (g := g) (mem_inter.mpr ⟨hd, hdw⟩) with k | k
  · exact ⟨h.1.symm.trans k.1, h.2.symm.trans k.2⟩
  · exfalso
    have h1 := congrArg o (h.1.symm.trans k.1)
    have h2 := congrArg o (h.2.symm.trans k.2)
    omega
  · exfalso
    have h1 := congrArg o (h.1.symm.trans k.1)
    have h2 := congrArg o (h.2.symm.trans k.2)
    omega
  · exact ⟨h.2.symm.trans k.2, h.1.symm.trans k.1⟩

private theorem bool_pair_indicator (a d : Bool) :
    (∑ b : Bool, if a ≠ b ∧ d ≠ b then (1 : ℝ) else 0) =
      (1 + shade a * shade d) / 2 := by
  cases a <;> cases d <;> norm_num [shade]

private theorem bool_four_indicator (a d e f : Bool) :
    (∑ b : Bool, if a = b ∧ d = b ∧ e = !b ∧ f = !b then (1 : ℝ) else 0) =
      (1 + shade a * shade d - shade a * shade e - shade a * shade f -
        shade d * shade e - shade d * shade f + shade e * shade f +
        shade a * shade d * shade e * shade f) / 8 := by
  cases a <;> cases d <;> cases e <;> cases f <;> norm_num [shade]

/-- Two edges from a vertex to distinct later vertices. -/
def TwoLater (g : E → V × V) (o : V → ℕ) (v : V) : Prop :=
  ∃ a b : E, ∃ u w : V, a ≠ b ∧ a ∈ star g v ∧ a ∈ star g u ∧
    b ∈ star g v ∧ b ∈ star g w ∧ o v < o u ∧ o u < o w

theorem order_gain (o : V → ℕ) (ho : Function.Injective o)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hpair : ∀ a b, a ≠ b → ∑ i, p i * (shade (x i a) * shade (x i b)) = 0)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hfour : ∀ a b d e, γ - 1 ≤ ∑ i, p i *
      (shade (x i a) * shade (x i b) * shade (x i d) * shade (x i e)))
    {l : I × Bool → V → V}
    (he : ∀ i b e, x i e = b → l (i,b) (g e).1 = l (i,b) (g e).2)
    (G : Finset V) (hG : ∀ v ∈ G, TwoLater g o v)
    (hG4 : ∀ v ∈ G, (star g v).card ≤ 4) :
    (∑ k, p k.1 * ((univ.image (l k)).card : ℝ)) ≤
      (1/2 - γ/32) * (Fintype.card V : ℝ) + 49/32 * ((Fintype.card V : ℝ) - G.card) +
        (∑ v ∈ Gᶜ, ((star g v).card : ℝ)) / 32 := by
  classical
  choose A B U W hAB hAv hAu hBv hBw hvU hUW using fun v : ↥G ↦ hG v v.property
  have hvW (v : ↥G) : o v < o (W v) := lt_trans (hvU v) (hUW v)
  have hcross (v : ↥G) (hu : U v ∈ G) :
      A v ≠ A ⟨U v, hu⟩ ∧ A v ≠ B ⟨U v, hu⟩ ∧
        B v ≠ A ⟨U v, hu⟩ ∧ B v ≠ B ⟨U v, hu⟩ := by
    have hvune : (v : V) ≠ U v := fun h ↦ (ne_of_lt (hvU v)) (congrArg o h)
    constructor
    · intro h
      exact hvune (ordered_edge_eq (hAv v) (hAu v) (hvU v)
        (hAv ⟨U v, hu⟩) (hAu ⟨U v, hu⟩) (hvU ⟨U v, hu⟩) h).1
    constructor
    · intro h
      exact hvune (ordered_edge_eq (hAv v) (hAu v) (hvU v)
        (hBv ⟨U v, hu⟩) (hBw ⟨U v, hu⟩) (hvW ⟨U v, hu⟩) h).1
    constructor
    · intro h
      exact hvune (ordered_edge_eq (hBv v) (hBw v) (hvW v)
        (hAv ⟨U v, hu⟩) (hAu ⟨U v, hu⟩) (hvU ⟨U v, hu⟩) h).1
    · intro h
      exact hvune (ordered_edge_eq (hBv v) (hBw v) (hvW v)
        (hBv ⟨U v, hu⟩) (hBw ⟨U v, hu⟩) (hvW ⟨U v, hu⟩) h).1
  have hlabel (i : I) (b : Bool) (e : E) (s t : V)
      (hes : e ∈ star g s) (het : e ∈ star g t) (hst : s ≠ t) (hx : x i e = b) :
      l (i,b) s = l (i,b) t := by
    have hl := he i b e hx
    rcases star_inter_ends hst (g := g) (mem_inter.mpr ⟨hes, het⟩) with h | h
    · simpa [h.1, h.2] using hl
    · simpa [h.1, h.2] using hl.symm
  let Base (i : I) (b : Bool) := univ.filter fun v : ↥G ↦
    x i (A v) ≠ b ∧ x i (B v) ≠ b
  let Rescue (i : I) (b : Bool) := univ.filter fun u : ↥G ↦ ∃ v : ↥G,
    U v = u ∧ x i (A v) = b ∧ x i (B v) = b ∧
      x i (A u) = !b ∧ x i (B u) = !b
  have hRescueBase (i : I) (b : Bool) : Rescue i b ⊆ Base i b := by
    intro u hu
    obtain ⟨_, v, hvu, _, _, hA, hB⟩ := by simpa [Rescue] using hu
    simp only [Base, mem_filter, mem_univ, true_and]
    exact ⟨by rw [hA]; simp, by rw [hB]; simp⟩
  have hrank (i : I) (b : Bool) :
      (univ.image (l (i,b))).card ≤ Gᶜ.card + (Base i b).card - (Rescue i b).card := by
    let Good := Gᶜ ∪ ((Base i b \ Rescue i b).image Subtype.val)
    have hmax : univ.filter (Maximal o (l (i,b))) ⊆ Good := by
      intro v hv
      have hm := (mem_filter.mp hv).2
      by_cases hvG : v ∈ G
      · have hA : x i (A ⟨v, hvG⟩) ≠ b := by
          intro hx
          have hvUne : v ≠ U ⟨v, hvG⟩ := fun h ↦
            (ne_of_lt (hvU ⟨v, hvG⟩)) (congrArg o h)
          have hlabels := (hlabel i b (A ⟨v, hvG⟩) v (U ⟨v, hvG⟩)
            (hAv ⟨v, hvG⟩) (hAu ⟨v, hvG⟩) hvUne hx).symm
          exact (not_le_of_gt (hvU ⟨v, hvG⟩)) (hm _ hlabels)
        have hB : x i (B ⟨v, hvG⟩) ≠ b := by
          intro hx
          have hvWne : v ≠ W ⟨v, hvG⟩ := fun h ↦
            (ne_of_lt (hvW ⟨v, hvG⟩)) (congrArg o h)
          have hlabels := (hlabel i b (B ⟨v, hvG⟩) v (W ⟨v, hvG⟩)
            (hBv ⟨v, hvG⟩) (hBw ⟨v, hvG⟩) hvWne hx).symm
          exact (not_le_of_gt (hvW ⟨v, hvG⟩)) (hm _ hlabels)
        have hvBase : ⟨v, hvG⟩ ∈ Base i b := by simp [Base, hA, hB]
        have hvRescue : ⟨v, hvG⟩ ∉ Rescue i b := by
          intro hr
          obtain ⟨_, z, hzv, hAz, hBz, _, _⟩ := mem_filter.mp hr
          have hzUne : (z : V) ≠ U z := fun h ↦ (ne_of_lt (hvU z)) (congrArg o h)
          have hzWne : (z : V) ≠ W z := fun h ↦ (ne_of_lt (hvW z)) (congrArg o h)
          have hLA := hlabel i b (A z) z (U z) (hAv z) (hAu z) hzUne hAz
          have hLB := hlabel i b (B z) z (W z) (hBv z) (hBw z) hzWne hBz
          have hlabels : l (i,b) (W z) = l (i,b) (U z) := hLB.symm.trans hLA
          change U z = v at hzv
          rw [hzv] at hlabels
          have hbound := hm _ hlabels
          have hzvo := congrArg o hzv
          have hlt := hUW z
          omega
        exact mem_union.mpr (Or.inr (mem_image.mpr
          ⟨⟨v, hvG⟩, mem_sdiff.mpr ⟨hvBase, hvRescue⟩, rfl⟩))
      · exact mem_union.mpr (Or.inl (by simpa using hvG))
    have hi := (image_card_le_maximal o (l (i,b))).trans (card_le_card hmax)
    have hdisj : Disjoint Gᶜ ((Base i b \ Rescue i b).image Subtype.val) := by
      apply disjoint_left.mpr
      intro v hvC hvB
      obtain ⟨u, _, rfl⟩ := mem_image.mp hvB
      simp at hvC
    have hcardGood : Good.card = Gᶜ.card + ((Base i b).card - (Rescue i b).card) := by
      dsimp [Good]
      rw [card_union_of_disjoint hdisj,
        card_image_of_injective _ Subtype.val_injective, card_sdiff (hRescueBase i b)]
    rw [hcardGood] at hi
    have hle := card_le_card (hRescueBase i b)
    omega
  have hAinj : Function.Injective A := by
    intro v z h
    apply Subtype.ext
    apply ho
    exact congrArg o (ordered_edge_eq (hAv v) (hAu v) (hvU v)
      (hAv z) (hAu z) (hvU z) h).1
  have hBaseOne (v : ↥G) :
      ∑ i, ∑ b, p i * (if x i (A v) ≠ b ∧ x i (B v) ≠ b then (1 : ℝ) else 0) = 1 / 2 := by
    calc
      ∑ i, ∑ b, p i * (if x i (A v) ≠ b ∧ x i (B v) ≠ b then (1 : ℝ) else 0) =
          ∑ i, p i * (∑ b, if x i (A v) ≠ b ∧ x i (B v) ≠ b then (1 : ℝ) else 0) := by
            apply sum_congr rfl
            intro i _
            rw [mul_sum]
      _ = ∑ i, p i * ((1 + shade (x i (A v)) * shade (x i (B v))) / 2) := by
            apply sum_congr rfl
            intro i _
            rw [bool_pair_indicator]
      _ = ((∑ i, p i) + ∑ i, p i *
          (shade (x i (A v)) * shade (x i (B v)))) / 2 := by
            simp_rw [← mul_div_assoc]
            rw [← sum_add_distrib, ← sum_div]
            congr 1
            apply sum_congr rfl
            intro i _
            ring
      _ = 1 / 2 := by rw [hp1, hpair (A v) (B v) (hAB v)]; norm_num
  have hBaseMass :
      ∑ i, ∑ b, p i * ((Base i b).card : ℝ) = (G.card : ℝ) / 2 := by
    calc
      _ = ∑ i, ∑ b, ∑ v : ↥G,
          p i * (if x i (A v) ≠ b ∧ x i (B v) ≠ b then (1 : ℝ) else 0) := by
            simp only [Base, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
              Nat.cast_zero, mul_sum]
      _ = ∑ i, ∑ v : ↥G, ∑ b,
          p i * (if x i (A v) ≠ b ∧ x i (B v) ≠ b then (1 : ℝ) else 0) := by
            apply sum_congr rfl
            intro i _
            rw [sum_comm]
      _ = ∑ v : ↥G, ∑ i, ∑ b,
          p i * (if x i (A v) ≠ b ∧ x i (B v) ≠ b then (1 : ℝ) else 0) := by
            rw [sum_comm]
      _ = ∑ _v : ↥G, (1 / 2 : ℝ) := by
            apply sum_congr rfl
            intro v _
            exact hBaseOne v
      _ = _ := by simp; ring
  let Inside : Type := {v : ↥G // U v ∈ G}
  let target (v : Inside) : ↥G := ⟨U v.1, v.2⟩
  let Event (i : I) (b : Bool) := univ.filter fun v : Inside ↦
    x i (A v.1) = b ∧ x i (B v.1) = b ∧
      x i (A (target v)) = !b ∧ x i (B (target v)) = !b
  have hEventMap (i : I) (b : Bool) (v : Inside) (hv : v ∈ Event i b) :
      target v ∈ Rescue i b := by
    obtain ⟨_, hA, hB, hAu, hBu⟩ := mem_filter.mp hv
    simp only [Rescue, mem_filter, mem_univ, true_and]
    exact ⟨v.1, rfl, hA, hB, hAu, hBu⟩
  have hEventCard (i : I) (b : Bool) :
      (Event i b).card ≤ 4 * (Rescue i b).card := by
    apply card_le_mul_card_image_of_maps_to (f := target) (hEventMap i b) 4
    intro u hu
    let F := (Event i b).filter fun v ↦ target v = u
    have hFi : F.card = (F.image fun v ↦ A v.1).card := by
      rw [card_image_of_injective]
      intro v z h
      exact Subtype.ext (hAinj h)
    change F.card ≤ 4
    rw [hFi]
    calc
      (F.image fun v ↦ A v.1).card ≤ (star g u).card := by
        apply card_le_card
        intro e heF
        obtain ⟨v, hvF, rfl⟩ := mem_image.mp heF
        have hvu := (mem_filter.mp hvF).2
        rw [← hvu]
        exact hAu v.1
      _ ≤ 4 := hG4 u u.property
  have hFourOne (v : Inside) :
      γ / 8 ≤ ∑ i, ∑ b, p i *
        (if x i (A v.1) = b ∧ x i (B v.1) = b ∧
          x i (A (target v)) = !b ∧ x i (B (target v)) = !b then (1 : ℝ) else 0) := by
    let a := A v.1
    let d := B v.1
    let e := A (target v)
    let f := B (target v)
    have had : a ≠ d := hAB v.1
    have hef : e ≠ f := hAB (target v)
    have hc := hcross v.1 v.2
    have hae : a ≠ e := hc.1
    have haf : a ≠ f := hc.2.1
    have hde : d ≠ e := hc.2.2.1
    have hdf : d ≠ f := hc.2.2.2
    have hcalc :
        ∑ i, ∑ b, p i *
          (if x i a = b ∧ x i d = b ∧ x i e = !b ∧ x i f = !b then (1 : ℝ) else 0) =
          (1 + ∑ i, p i *
            (shade (x i a) * shade (x i d) * shade (x i e) * shade (x i f))) / 8 := by
      calc
        _ = ∑ i, p i * (∑ b,
            if x i a = b ∧ x i d = b ∧ x i e = !b ∧ x i f = !b then (1 : ℝ) else 0) := by
              apply sum_congr rfl
              intro i _
              rw [mul_sum]
        _ = ∑ i, p i * ((1 + shade (x i a) * shade (x i d) -
            shade (x i a) * shade (x i e) - shade (x i a) * shade (x i f) -
            shade (x i d) * shade (x i e) - shade (x i d) * shade (x i f) +
            shade (x i e) * shade (x i f) +
            shade (x i a) * shade (x i d) * shade (x i e) * shade (x i f)) / 8) := by
              apply sum_congr rfl
              intro i _
              rw [bool_four_indicator]
        _ = (1 + ∑ i, p i *
            (shade (x i a) * shade (x i d) * shade (x i e) * shade (x i f))) / 8 := by
              simp_rw [← mul_div_assoc]
              rw [← sum_div]
              congr 1
              simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib]
              rw [hpair a d had, hpair a e hae, hpair a f haf, hpair d e hde,
                hpair d f hdf, hpair e f hef, hp1]
              ring
    change γ / 8 ≤ ∑ i, ∑ b, p i *
      (if x i a = b ∧ x i d = b ∧ x i e = !b ∧ x i f = !b then (1 : ℝ) else 0)
    rw [hcalc]
    linarith [hfour a d e f]
  have hEventMass :
      γ * (Fintype.card Inside : ℝ) / 8 ≤
        ∑ i, ∑ b, p i * ((Event i b).card : ℝ) := by
    calc
      γ * (Fintype.card Inside : ℝ) / 8 = ∑ _v : Inside, (γ / 8 : ℝ) := by simp; ring
      _ ≤ ∑ v : Inside, ∑ i, ∑ b, p i *
          (if x i (A v.1) = b ∧ x i (B v.1) = b ∧
            x i (A (target v)) = !b ∧ x i (B (target v)) = !b then (1 : ℝ) else 0) :=
            sum_le_sum fun v _ ↦ hFourOne v
      _ = ∑ i, ∑ b, ∑ v : Inside, p i *
          (if x i (A v.1) = b ∧ x i (B v.1) = b ∧
            x i (A (target v)) = !b ∧ x i (B (target v)) = !b then (1 : ℝ) else 0) := by
            rw [sum_comm]
            apply sum_congr rfl
            intro i _
            rw [sum_comm]
      _ = _ := by
            simp only [Event, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
              Nat.cast_zero, mul_sum]
  have hEventRescue :
      ∑ i, ∑ b, p i * ((Event i b).card : ℝ) ≤
        4 * ∑ i, ∑ b, p i * ((Rescue i b).card : ℝ) := by
    calc
      _ ≤ ∑ i, ∑ b, p i * (4 * (Rescue i b).card : ℝ) := by
            apply sum_le_sum
            intro i _
            apply sum_le_sum
            intro b _
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hEventCard i b) (hp i)
      _ = _ := by
            rw [mul_sum]
            apply sum_congr rfl
            intro i _
            rw [mul_sum]
            apply sum_congr rfl
            intro b _
            ring
  have hRescueLower :
      γ * (Fintype.card Inside : ℝ) / 32 ≤
        ∑ i, ∑ b, p i * ((Rescue i b).card : ℝ) := by
    linarith
  let Outside := univ.filter fun v : ↥G ↦ U v ∉ G
  have hOutsideFiber (u : V) :
      ((Outside.filter fun v ↦ U v = u).card) ≤ (star g u).card := by
    let F := Outside.filter fun v ↦ U v = u
    have hFi : F.card = (F.image A).card := by
      rw [card_image_of_injective _ hAinj]
    rw [show (Outside.filter fun v ↦ U v = u) = F by rfl, hFi]
    apply card_le_card
    intro e heF
    obtain ⟨v, hvF, rfl⟩ := mem_image.mp heF
    have hvu := (mem_filter.mp hvF).2
    rw [← hvu]
    exact hAu v
  have hOutsideCard : Outside.card ≤ ∑ u ∈ Gᶜ, (star g u).card := by
    calc
      Outside.card = ∑ u ∈ Gᶜ, (Outside.filter fun v ↦ U v = u).card := by
        apply card_eq_sum_card_fiberwise
        intro v hv
        have hvout := (mem_filter.mp hv).2
        simpa using hvout
      _ ≤ _ := sum_le_sum fun u _ ↦ hOutsideFiber u
  have hInsideCard : Fintype.card Inside + Outside.card = G.card := by
    change Fintype.card {v : ↥G // U v ∈ G} + Outside.card = G.card
    rw [Fintype.card_subtype]
    simpa [Outside] using
      (filter_card_add_filter_neg_card_eq_card (s := (univ : Finset ↥G)) (fun v ↦ U v ∈ G))
  let D : ℝ := ∑ u ∈ Gᶜ, ((star g u).card : ℝ)
  have hOutsideCardReal : (Outside.card : ℝ) ≤ D := by
    dsimp [D]
    exact_mod_cast hOutsideCard
  have hInsideLower : (G.card : ℝ) - D ≤ Fintype.card Inside := by
    have hc : (Fintype.card Inside : ℝ) + Outside.card = G.card := by
      exact_mod_cast hInsideCard
    linarith
  have hRescueFinal :
      γ * ((G.card : ℝ) - D) / 32 ≤
        ∑ i, ∑ b, p i * ((Rescue i b).card : ℝ) := by
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInsideLower hγ) (by norm_num)).trans hRescueLower
  have hrankR (i : I) (b : Bool) :
      ((univ.image (l (i,b))).card : ℝ) ≤
        (Gᶜ.card : ℝ) + (Base i b).card - (Rescue i b).card := by
    have hle := card_le_card (hRescueBase i b)
    have h := hrank i b
    have hc : (((univ.image (l (i,b))).card : ℝ)) ≤
        (((Gᶜ.card + (Base i b).card - (Rescue i b).card : ℕ) : ℝ)) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : (Rescue i b).card ≤ Gᶜ.card + (Base i b).card),
      Nat.cast_add] at hc
    exact hc
  have hRankMass :
      (∑ k, p k.1 * ((univ.image (l k)).card : ℝ)) ≤
        2 * (Gᶜ.card : ℝ) + (G.card : ℝ) / 2 -
          ∑ i, ∑ b, p i * ((Rescue i b).card : ℝ) := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i, ∑ b, p i *
          ((Gᶜ.card : ℝ) + (Base i b).card - (Rescue i b).card) := by
            apply sum_le_sum
            intro i _
            apply sum_le_sum
            intro b _
            exact mul_le_mul_of_nonneg_left (hrankR i b) (hp i)
      _ = 2 * (Gᶜ.card : ℝ) +
          (∑ i, ∑ b, p i * ((Base i b).card : ℝ)) -
          ∑ i, ∑ b, p i * ((Rescue i b).card : ℝ) := by
            simp only [Fintype.sum_bool, mul_add, mul_sub, sum_add_distrib,
              sum_sub_distrib]
            have hc : ∑ i, p i * (Gᶜ.card : ℝ) = (Gᶜ.card : ℝ) := by
              rw [← sum_mul, hp1, one_mul]
            rw [hc]
            ring
      _ = _ := by rw [hBaseMass]
  have hcards : (G.card : ℝ) + (Gᶜ.card : ℝ) = Fintype.card V := by
    exact_mod_cast (show G.card + Gᶜ.card = Fintype.card V by simp)
  have hD : 0 ≤ D := sum_nonneg fun u _ ↦ by positivity
  apply hRankMass.trans
  rw [show ∑ v ∈ Gᶜ, ((star g v).card : ℝ) = D by rfl]
  have hloss := mul_le_of_le_one_left (add_nonneg (Nat.cast_nonneg Gᶜ.card) hD) hγ'
  linarith only [hcards,hRescueFinal,hloss,hD,(Nat.cast_nonneg Gᶜ.card : (0:ℝ) ≤ (Gᶜ.card : ℝ)),
    congrArg (fun a => γ * a) hcards]

#print axioms order_gain

end
end RailBridge.Paired
