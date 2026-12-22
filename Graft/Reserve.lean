import Graft.Frame

/-!
# A second outward contact at the port opposite the first arrival
-/

namespace Graft.Layout

open Finset
open scoped Classical

noncomputable section

private def incidentPort {I E : Type} [LinearOrder I]
    (D : Layout I E) (i : I) (e : E) : I × Bool :=
  if (D.a e).1 = i then D.a e else D.b e

private theorem incidentPort_eq_of_inc {I E : Type} [LinearOrder I]
    (D : Layout I E) {i : I} {e : E}
    (hi : D.inc i e) : (D.incidentPort i e).1 = i := by
  rcases hi with hi | hi
  · simp [incidentPort, hi]
  · have ha : (D.a e).1 ≠ i := by
      intro h
      have hlt := D.lt e
      rw [h, hi] at hlt
      exact (lt_irrefl _ hlt)
    simp [incidentPort, ha, hi]

private theorem incidentPort_port {I E : Type} [LinearOrder I]
    (D : Layout I E) {i : I} {e : E}
    (hi : D.inc i e) : D.port (D.incidentPort i e) e := by
  rcases hi with hi | hi
  · simp [incidentPort, hi, port]
  · have ha : (D.a e).1 ≠ i := by
      intro h
      have hlt := D.lt e
      rw [h, hi] at hlt
      exact (lt_irrefl _ hlt)
    simp [incidentPort, ha, port]

private theorem port_incidentPort {I E : Type} [LinearOrder I]
    (D : Layout I E) {p : I × Bool} {e : E}
    (hp : D.port p e) : D.incidentPort p.1 e = p := by
  rcases hp with hp | hp
  · simp [incidentPort, hp]
  · have ha : (D.a e).1 ≠ p.1 := by
      intro h
      have hlt := D.lt e
      rw [h, hp] at hlt
      exact (lt_irrefl _ hlt)
    simp [incidentPort, ha, hp]

private theorem out_not_last {I E : Type} [LinearOrder I]
    (D : Layout I E) {i : I} {e : E}
    (he : D.out i e) : ¬ D.last i := by
  rw [out] at he
  rw [last]
  push_neg
  exact ⟨(D.b e).1, he.2, he.1 ▸ D.lt e⟩

private theorem same_out {I E : Type} [LinearOrder I]
    (D : Layout I E) {e : E}
    (he : D.same (D.a e).1 (D.b e).1) : D.out (D.a e).1 e :=
  ⟨rfl, he⟩

private theorem out_same {I E : Type} [LinearOrder I]
    (D : Layout I E) {i : I} {e : E}
    (he : D.out i e) : D.same (D.a e).1 (D.b e).1 := by
  rw [out] at he
  simpa only [he.1] using he.2

private theorem inc_touches {I E : Type} [LinearOrder I]
    (D : Layout I E) {i : I} {e : E}
    (he : D.inc i e) : D.touches (D.side i) e := by
  rcases he with he | he
  · exact Or.inl (congrArg D.side he)
  · exact Or.inr (congrArg D.side he)

private theorem out_port_a {I E : Type} [LinearOrder I]
    (D : Layout I E) {p : I × Bool} {e : E}
    (ho : D.out p.1 e) (hp : D.port p e) : D.a e = p := by
  rcases hp with hp | hp
  · exact hp
  · have hlt := D.lt e
    have ha := ho.1
    rw [ha, hp] at hlt
    exact (lt_irrefl _ hlt).elim

theorem reserve {I E : Type} [Fintype I] [LinearOrder I] [Fintype E]
    (D : Layout I E) {q : ℕ} (h : D.Counts q)
    (X : Bool → Fin q → Finset E) (hx : ∀ s r, D.Pick s (X s r))
    (hu : ∀ s e, D.touches s e → ∃! r, e ∈ X s r) :
    ∃ P : Equiv.Perm E,
      (∀ e, ¬ D.same (D.a e).1 (D.b e).1 → P e = e) ∧
      (∀ i e, D.out i e → D.out i (P e)) ∧
      ∀ i r, ¬ D.last i → ∃ e ∈ X (D.side i) r, D.out i e ∧
        ∀ d ∈ X (D.side i) r, D.inc i d → d ≠ e →
          ¬ D.port (D.a (P e)) d := by
  let N := {i : I // ¬ D.last i}
  have hout_card (i : N) (r : Fin q) :
      ((X (D.side i) r).filter (D.out i)).card = 1 := by
    have hs : D.slot i true = D.out i := by
      funext e
      simp [Graft.Layout.slot, i.property]
    rw [← hs]
    exact (hx (D.side i) r).one i rfl true
  have hother_card (i : N) (r : Fin q) :
      ((X (D.side i) r).filter fun e ↦ D.inc i e ∧ ¬ D.out i e).card = 1 := by
    have hs : (X (D.side i) r).filter (D.slot i false) =
        (X (D.side i) r).filter fun e ↦ D.inc i e ∧ ¬ D.out i e := by
      ext e
      simp [Graft.Layout.slot, i.property]
    rw [← hs]
    exact (hx (D.side i) r).one i rfl false
  choose oe hoe using fun i r ↦ card_eq_one.mp (hout_card i r)
  choose de hde using fun i r ↦ card_eq_one.mp (hother_card i r)
  have hoe_mem (i : N) (r : Fin q) : oe i r ∈ X (D.side i) r ∧ D.out i (oe i r) := by
    exact mem_filter.mp (by rw [hoe i r]; exact mem_singleton_self _)
  have hde_mem (i : N) (r : Fin q) :
      de i r ∈ X (D.side i) r ∧ D.inc i (de i r) ∧ ¬ D.out i (de i r) := by
    exact mem_filter.mp (by rw [hde i r]; exact mem_singleton_self _)
  let H := {e : E // D.same (D.a e).1 (D.b e).1}
  let K := {z : I × E //
    ¬ D.last z.1 ∧ D.inc z.1 z.2 ∧ ¬ D.out z.1 z.2}
  let outMap : N × Fin q → H := fun z ↦
    ⟨oe z.1 z.2, D.out_same (hoe_mem z.1 z.2).2⟩
  have outMap_inj : Function.Injective outMap := by
    rintro ⟨i, r⟩ ⟨j, s⟩ heq
    have hedge : oe i r = oe j s := congrArg Subtype.val heq
    have hoi := (hoe_mem i r).2
    have hoj := (hoe_mem j s).2
    have hijv : (i : I) = j := by
      calc
        (i : I) = (D.a (oe i r)).1 := hoi.1.symm
        _ = (D.a (oe j s)).1 := congrArg (fun e ↦ (D.a e).1) hedge
        _ = (j : I) := hoj.1
    have hij : i = j := Subtype.ext hijv
    subst j
    have ht := hu (D.side i) (oe i r) (D.inc_touches (Or.inl hoi.1))
    have hsmem : oe i r ∈ X (D.side i) s := by
      rw [hedge]
      exact (hoe_mem i s).1
    have hrs : r = s := ht.unique (hoe_mem i r).1 hsmem
    exact Prod.ext rfl hrs
  have outMap_surj : Function.Surjective outMap := by
    intro e
    have ho : D.out (D.a e.val).1 e.val := D.same_out e.property
    let i : N := ⟨(D.a e.val).1, D.out_not_last ho⟩
    obtain ⟨r, hr, _⟩ := hu (D.side i) e.val (D.inc_touches (Or.inl ho.1))
    have hm : e.val ∈ (X (D.side i) r).filter (D.out i) :=
      mem_filter.mpr ⟨hr, ho⟩
    rw [hoe i r] at hm
    have heq : oe i r = e.val := (mem_singleton.mp hm).symm
    exact ⟨(i, r), Subtype.ext heq⟩
  let outEquiv : N × Fin q ≃ H := Equiv.ofBijective outMap ⟨outMap_inj, outMap_surj⟩
  let otherMap : N × Fin q → K := fun z ↦
    ⟨(z.1, de z.1 z.2), z.1.property, (hde_mem z.1 z.2).2.1,
      (hde_mem z.1 z.2).2.2⟩
  have otherMap_inj : Function.Injective otherMap := by
    rintro ⟨i, r⟩ ⟨j, s⟩ heq
    have hijv : (i : I) = j := congrArg (fun z : K ↦ z.val.1) heq
    have hij : i = j := Subtype.ext hijv
    subst j
    have hedge : de i r = de i s := by
      exact congrArg (fun z : K ↦ z.val.2) heq
    have hinc := (hde_mem i r).2.1
    have ht := hu (D.side i) (de i r) (D.inc_touches hinc)
    have hsmem : de i r ∈ X (D.side i) s := by
      rw [hedge]
      exact (hde_mem i s).1
    have hrs : r = s := ht.unique (hde_mem i r).1 hsmem
    exact Prod.ext rfl hrs
  have otherMap_surj : Function.Surjective otherMap := by
    intro z
    let i : N := ⟨z.val.1, z.property.1⟩
    have hinc : D.inc i z.val.2 := z.property.2.1
    obtain ⟨r, hr, _⟩ := hu (D.side i) z.val.2 (D.inc_touches hinc)
    have hm : z.val.2 ∈
        (X (D.side i) r).filter (fun e ↦ D.inc i e ∧ ¬ D.out i e) :=
      mem_filter.mpr ⟨hr, z.property.2⟩
    rw [hde i r] at hm
    have heq : de i r = z.val.2 := (mem_singleton.mp hm).symm
    refine ⟨(i, r), Subtype.ext ?_⟩
    exact Prod.ext rfl heq
  let otherEquiv : N × Fin q ≃ K :=
    Equiv.ofBijective otherMap ⟨otherMap_inj, otherMap_surj⟩
  let φ : H ≃ K := outEquiv.symm.trans otherEquiv
  have hφ (z : N × Fin q) : φ (outMap z) = otherMap z := by
    change otherEquiv (outEquiv.symm (outEquiv z)) = otherEquiv z
    rw [Equiv.symm_apply_apply]
  let kNeed := fun z : K ↦
    (z.val.1, !(D.incidentPort z.val.1 z.val.2).2)
  let need := fun e : H ↦ kNeed (φ e)
  let havePort := fun e : H ↦ D.a e.val
  let S := fun p : I × Bool ↦
    univ.filter fun e : E ↦ D.out p.1 e ∧ D.a e = p
  let R := fun p : I × Bool ↦
    univ.filter fun e : E ↦ D.port p e ∧ ¬ D.out p.1 e
  have port_split (p : I × Bool) :
      S p ∪ R p = univ.filter (D.port p) := by
    ext e
    constructor
    · intro he
      rcases mem_union.mp he with he | he
      · exact mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp he).2.2⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩
    · intro he
      have hp := (mem_filter.mp he).2
      by_cases ho : D.out p.1 e
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_univ _, ho, D.out_port_a ho hp⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hp, ho⟩)
  have port_disjoint (p : I × Bool) : Disjoint (S p) (R p) := by
    rw [disjoint_left]
    intro e heS heR
    exact (mem_filter.mp heR).2.2 (mem_filter.mp heS).2.1
  have port_card (p : I × Bool) : (S p).card + (R p).card = q := by
    rw [← card_union_of_disjoint (port_disjoint p), port_split, h.ports]
  have out_split (i : I) :
      S (i, false) ∪ S (i, true) = univ.filter (D.out i) := by
    ext e
    constructor
    · intro he
      rcases mem_union.mp he with he | he
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩
    · intro he
      have ho := (mem_filter.mp he).2
      have ha : (D.a e).1 = i := ho.1
      cases hc : (D.a e).2
      · apply mem_union_left
        exact mem_filter.mpr ⟨mem_univ _, ho, Prod.ext ha hc⟩
      · apply mem_union_right
        exact mem_filter.mpr ⟨mem_univ _, ho, Prod.ext ha hc⟩
  have out_disjoint (i : I) : Disjoint (S (i, false)) (S (i, true)) := by
    rw [disjoint_left]
    intro e hef het
    have hf := (mem_filter.mp hef).2.2
    have ht := (mem_filter.mp het).2.2
    rw [hf] at ht
    simp at ht
  have out_card (i : I) (hi : ¬ D.last i) :
      (S (i, false)).card + (S (i, true)).card = q := by
    rw [← card_union_of_disjoint (out_disjoint i), out_split, h.later i hi]
  have balance (i : I) (hi : ¬ D.last i) (c : Bool) :
      (S (i, c)).card = (R (i, !c)).card := by
    have hfalse := port_card (i, false)
    have htrue := port_card (i, true)
    have hout := out_card i hi
    cases c <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have havePort_card (p : I × Bool) :
      Fintype.card {e : H // havePort e = p} = (S p).card := by
    rw [Fintype.card_subtype]
    apply card_bij (fun e _ ↦ e.val)
    · intro e he
      have hp := (mem_filter.mp he).2
      change D.a e.val = p at hp
      have ho := D.same_out e.property
      rw [hp] at ho
      exact mem_filter.mpr ⟨mem_univ _, ho, hp⟩
    · intro e _ d _ hed
      exact Subtype.ext hed
    · intro e he
      have he' := (mem_filter.mp he).2
      let z : H := ⟨e, D.out_same he'.1⟩
      refine ⟨z, mem_filter.mpr ⟨mem_univ _, he'.2⟩, rfl⟩
  have kNeed_card (p : I × Bool) (hp : ¬ D.last p.1) :
      Fintype.card {z : K // kNeed z = p} = (R (p.1, !p.2)).card := by
    rw [Fintype.card_subtype]
    apply card_bij (fun z _ ↦ z.val.2)
    · intro z hz
      have hk := (mem_filter.mp hz).2
      have hfirst : z.val.1 = p.1 := congrArg Prod.fst hk
      have hport := D.incidentPort_port z.property.2.1
      have hsecond : (D.incidentPort z.val.1 z.val.2).2 = !p.2 := by
        have hb := congrArg Prod.snd hk
        cases hc : (D.incidentPort z.val.1 z.val.2).2 <;> cases hp' : p.2 <;>
          simp [kNeed, hc, hp'] at hb ⊢
      have heq : D.incidentPort z.val.1 z.val.2 = (p.1, !p.2) :=
        Prod.ext ((D.incidentPort_eq_of_inc z.property.2.1).trans hfirst) hsecond
      rw [heq] at hport
      exact mem_filter.mpr ⟨mem_univ _, hport, hfirst ▸ z.property.2.2⟩
    · intro z hz w hw heq
      apply Subtype.ext
      apply Prod.ext
      · have hz' := congrArg Prod.fst (mem_filter.mp hz).2
        have hw' := congrArg Prod.fst (mem_filter.mp hw).2
        exact hz'.trans hw'.symm
      · exact heq
    · intro e he
      have he' := (mem_filter.mp he).2
      have hinc : D.inc p.1 e := by
        rcases he'.1 with he' | he'
        · have ha : (D.a e).1 = p.1 := by
            simpa using congrArg Prod.fst he'
          exact Or.inl ha
        · have hb : (D.b e).1 = p.1 := by
            simpa using congrArg Prod.fst he'
          exact Or.inr hb
      let z : K := ⟨(p.1, e), hp, hinc, he'.2⟩
      refine ⟨z, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      have hip : D.incidentPort p.1 e = (p.1, !p.2) :=
        D.port_incidentPort he'.1
      change (p.1, !(D.incidentPort p.1 e).2) = p
      rw [hip]
      apply Prod.ext <;> simp
  have need_card (p : I × Bool) :
      Fintype.card {e : H // need e = p} = Fintype.card {e : H // havePort e = p} := by
    by_cases hp : D.last p.1
    · have hn : Fintype.card {e : H // need e = p} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun z ↦ ?_⟩
        have hfirst : (φ z.val).val.1 = p.1 := congrArg Prod.fst z.property
        have hnlast : ¬ D.last p.1 := by
          rw [← hfirst]
          exact (φ z.val).property.1
        exact hnlast hp
      have hh : Fintype.card {e : H // havePort e = p} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun z ↦ ?_⟩
        have ha : D.a z.val = p := z.property
        have ho : D.out p.1 z.val := by
          have hs := D.same_out z.val.property
          rw [ha] at hs
          exact hs
        exact (D.out_not_last ho) hp
      exact hn.trans hh.symm
    · calc
        Fintype.card {e : H // need e = p} =
            Fintype.card {z : K // kNeed z = p} := by
          apply Fintype.card_congr
          exact Equiv.subtypeEquiv φ (fun _ ↦ Iff.rfl)
        _ = (R (p.1, !p.2)).card := kNeed_card p hp
        _ = (S p).card := (balance p.1 hp p.2).symm
        _ = Fintype.card {e : H // havePort e = p} := (havePort_card p).symm
  let fibers : ∀ p : I × Bool,
      {e : H // need e = p} ≃ {e : H // havePort e = p} := fun p ↦
    Fintype.equivOfCardEq (need_card p)
  let Q : Equiv.Perm H := Equiv.ofFiberEquiv fibers
  have hQ (e : H) : havePort (Q e) = need e := Equiv.ofFiberEquiv_map fibers e
  have phi_first (e : H) : (φ e).val.1 = (D.a e.val).1 := by
    obtain ⟨z, rfl⟩ := outMap_surj e
    rw [hφ]
    exact (hoe_mem z.1 z.2).2.1.symm
  let P : Equiv.Perm E := Q.subtypeCongr (Equiv.refl {e : E // ¬ D.same (D.a e).1 (D.b e).1})
  refine ⟨P, ?_, ?_, ?_⟩
  · intro e he
    exact Equiv.Perm.subtypeCongr.right_apply Q _ he
  · intro i e he
    have hsame : D.same (D.a e).1 (D.b e).1 := D.out_same he
    have hP : P e = Q ⟨e, hsame⟩ :=
      Equiv.Perm.subtypeCongr.left_apply Q _ hsame
    rw [hP, out]
    have hport := hQ ⟨e, hsame⟩
    have hfirst : (D.a (Q ⟨e, hsame⟩)).1 = (D.a e).1 := by
      calc
        _ = (need ⟨e, hsame⟩).1 := congrArg Prod.fst hport
        _ = (φ ⟨e, hsame⟩).val.1 := rfl
        _ = _ := phi_first ⟨e, hsame⟩
    refine ⟨hfirst.trans he.1, ?_⟩
    have hs := (Q ⟨e, hsame⟩).property
    rw [hfirst.trans he.1] at hs
    exact hs
  · intro i r hi
    let ni : N := ⟨i, hi⟩
    let e := oe ni r
    have heX := (hoe_mem ni r).1
    have heout := (hoe_mem ni r).2
    have hsame := D.out_same heout
    refine ⟨e, heX, heout, ?_⟩
    intro d hdX hdinc hne
    have hdnot : ¬ D.out i d := by
      intro hdout
      have hm : d ∈ (X (D.side ni) r).filter (D.out ni) :=
        mem_filter.mpr ⟨hdX, hdout⟩
      rw [hoe ni r] at hm
      exact hne (mem_singleton.mp hm)
    have hm : d ∈
        (X (D.side ni) r).filter (fun z ↦ D.inc ni z ∧ ¬ D.out ni z) :=
      mem_filter.mpr ⟨hdX, hdinc, hdnot⟩
    rw [hde ni r] at hm
    have hdeq : d = de ni r := mem_singleton.mp hm
    have hφe : φ ⟨e, hsame⟩ = otherMap (ni, r) := by
      exact hφ (ni, r)
    have hPe : D.a (P e) =
        (i, !(D.incidentPort i d).2) := by
      have hsub : P e = Q ⟨e, hsame⟩ :=
        Equiv.Perm.subtypeCongr.left_apply Q _ hsame
      rw [hsub]
      have hport := hQ ⟨e, hsame⟩
      change D.a (Q ⟨e, hsame⟩) = kNeed (φ ⟨e, hsame⟩) at hport
      rw [hφe] at hport
      simpa [havePort, need, kNeed, otherMap, hdeq] using hport
    rw [hPe]
    intro hp
    have hip := D.port_incidentPort hp
    have hfirst := congrArg Prod.fst hip
    have hsecond := congrArg Prod.snd hip
    simp only at hfirst
    cases hc : (D.incidentPort i d).2 <;> simp [hc] at hsecond

#print axioms reserve

end

end Graft.Layout
