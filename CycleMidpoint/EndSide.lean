import CycleMidpoint.Separator

namespace CycleMidpoint

variable {V : Type} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop}

/-- A boundary side has one permitted neighbor in its complement. -/
def BoundarySide (g : V → V → Prop) (A : Finset V) (q : V) : Prop :=
  A.Nonempty ∧ q ∉ A ∧
    ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, g a b → b ∈ A ∨ b = q

/-- A minimum boundary side has the smallest size of all boundary sides. -/
def MinimumBoundarySide (g : V → V → Prop) (A : Finset V) (q : V) : Prop :=
  BoundarySide g A q ∧
    ∀ ⦃C : Finset V⦄ ⦃r : V⦄, BoundarySide g C r → A.card ≤ C.card

/-- The relation induced on a finite vertex set. -/
def inducedRel (g : V → V → Prop) (B : Finset V) :
    {v : V // v ∈ B} → {v : V // v ∈ B} → Prop :=
  fun u v ↦ g u v

omit [Fintype V] [DecidableEq V] in
lemma inducedRel_symmetric (hsymm : Symmetric g) (B : Finset V) :
    Symmetric (inducedRel g B) := by
  intro u v huv
  exact hsymm huv

omit [Fintype V] [DecidableEq V] in
lemma inducedRel_irreflexive (hirr : Irreflexive g) (B : Finset V) :
    Irreflexive (inducedRel g B) := by
  intro u huu
  exact hirr u huu

/-- A finite type with two or more vertices has a minimum boundary side. -/
theorem exists_minimum_boundarySide
    (hcard : 2 ≤ Fintype.card V) :
    ∃ A q, MinimumBoundarySide g A q := by
  classical
  let P : Finset (Finset V × V) :=
    Finset.univ.filter fun p ↦ BoundarySide g p.1 p.2
  have hP : P.Nonempty := by
    letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let q : V := Classical.choice inferInstance
    obtain ⟨a, haq⟩ := exists_ne q
    let A : Finset V := Finset.univ.erase q
    have haA : a ∈ A := by simp [A, haq]
    have hside : BoundarySide g A q := by
      refine ⟨⟨a, haA⟩, by simp [A], ?_⟩
      intro x hx y hxy
      by_cases hyq : y = q
      · exact Or.inr hyq
      · exact Or.inl (by simp [A, hyq])
    exact ⟨(A, q), by simp [P, hside]⟩
  obtain ⟨p, hpP, hpmin⟩ := Finset.exists_min_image P (fun p ↦ p.1.card) hP
  refine ⟨p.1, p.2, ?_⟩
  have hside : BoundarySide g p.1 p.2 := by simpa [P] using hpP
  refine ⟨hside, ?_⟩
  intro C r hCr
  exact hpmin (C, r) (by simp [P, hCr])

omit [Fintype V] in
/-- Deletion of the boundary vertex leaves a minimum boundary side connected. -/
theorem MinimumBoundarySide.connectedAway_delete_boundary
    {A : Finset V} {q : V} (hmin : MinimumBoundarySide g A q) :
    let B := insert q A
    let qB : {v : V // v ∈ B} := ⟨q, Finset.mem_insert_self q A⟩
    ConnectedAway (inducedRel g B) {qB} := by
  classical
  dsimp only
  intro f hedge u hu v hv
  by_contra huv
  let B := insert q A
  let F : V → Bool := fun x ↦ if hx : x ∈ B then f ⟨x, hx⟩ else false
  let C : Finset V := A.filter fun x ↦ F x = f u
  have huA : u.1 ∈ A := by
    rcases Finset.mem_insert.mp u.property with huq | huA
    · apply (hu (by
        simp only [Finset.mem_singleton]
        apply Subtype.ext
        exact huq)).elim
    · exact huA
  have hvA : v.1 ∈ A := by
    rcases Finset.mem_insert.mp v.property with hvq | hvA
    · apply (hv (by
        simp only [Finset.mem_singleton]
        apply Subtype.ext
        exact hvq)).elim
    · exact hvA
  have hFu : F u.1 = f u := by
    unfold F
    rw [dif_pos u.property]
  have hFv : F v.1 = f v := by
    unfold F
    rw [dif_pos v.property]
  have huC : u.1 ∈ C := by simp [C, huA, hFu]
  have hvC : v.1 ∉ C := by
    simp only [C, Finset.mem_filter, hvA, true_and]
    rw [hFv]
    exact Ne.symm huv
  have hCside : BoundarySide g C q := by
    refine ⟨⟨u.1, huC⟩, ?_, ?_⟩
    · intro hqC
      have hqA : q ∈ A := (Finset.mem_filter.mp hqC).1
      exact hmin.1.2.1 hqA
    · intro x hxC y hxy
      obtain ⟨hxA, hxF⟩ := Finset.mem_filter.mp hxC
      rcases hmin.1.2.2 hxA hxy with hyA | hyq
      · left
        apply Finset.mem_filter.mpr
        refine ⟨hyA, ?_⟩
        have hxB : x ∈ B := Finset.mem_insert_of_mem hxA
        have hyB : y ∈ B := Finset.mem_insert_of_mem hyA
        have hxq : (⟨x, hxB⟩ : {w : V // w ∈ B}) ∉
            ({(⟨q, Finset.mem_insert_self q A⟩ : {w : V // w ∈ B})} :
              Finset {w : V // w ∈ B}) := by
          simp only [Finset.mem_singleton]
          intro heq
          have hxqv : x = q := congrArg Subtype.val heq
          exact hmin.1.2.1 (hxqv ▸ hxA)
        have hyq' : (⟨y, hyB⟩ : {w : V // w ∈ B}) ∉
            ({(⟨q, Finset.mem_insert_self q A⟩ : {w : V // w ∈ B})} :
              Finset {w : V // w ∈ B}) := by
          simp only [Finset.mem_singleton]
          intro heq
          have hyqv : y = q := congrArg Subtype.val heq
          exact hmin.1.2.1 (hyqv ▸ hyA)
        have heq := hedge ⟨x, hxB⟩ hxq ⟨y, hyB⟩ hyq' hxy
        have hFx : F x = f ⟨x, hxB⟩ := by simp [F, hxB]
        have hFy : F y = f ⟨y, hyB⟩ := by simp [F, hyB]
        exact hFy.trans (heq.symm.trans (hFx.symm.trans hxF))
      · exact Or.inr hyq
  have hcardle := hmin.2 hCside
  have hCsub : C ⊂ A := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro hAC
    exact hvC (hAC hvA)
  exact (Nat.not_le_of_lt (Finset.card_lt_card hCsub)) hcardle

omit [Fintype V] in
/-- Deletion of an interior vertex leaves a minimum boundary side connected. -/
theorem MinimumBoundarySide.connectedAway_delete_mem
    {A : Finset V} {q r : V} (hmin : MinimumBoundarySide g A q) (hrA : r ∈ A) :
    let B := insert q A
    let rB : {v : V // v ∈ B} := ⟨r, Finset.mem_insert_of_mem hrA⟩
    ConnectedAway (inducedRel g B) {rB} := by
  classical
  dsimp only
  intro f hedge u hu v hv
  by_contra huv
  let B := insert q A
  let qB : {x : V // x ∈ B} := ⟨q, Finset.mem_insert_self q A⟩
  let rB : {x : V // x ∈ B} := ⟨r, Finset.mem_insert_of_mem hrA⟩
  have hqr : q ≠ r := by
    intro h
    exact hmin.1.2.1 (h ▸ hrA)
  have hqsurv : qB ∉ ({rB} : Finset {x : V // x ∈ B}) := by
    simp only [Finset.mem_singleton]
    intro h
    exact hqr (congrArg Subtype.val h)
  obtain ⟨w, hw, hwq⟩ :
      ∃ w : {x : V // x ∈ B},
        w ∉ ({rB} : Finset {x : V // x ∈ B}) ∧ f w ≠ f qB := by
    by_cases huq : f u = f qB
    · refine ⟨v, hv, ?_⟩
      intro hvq
      exact huv (huq.trans hvq.symm)
    · exact ⟨u, hu, huq⟩
  have hwA : w.1 ∈ A := by
    rcases Finset.mem_insert.mp w.property with hwqv | hwA
    · have hwqB : w = qB := by
        apply Subtype.ext
        exact hwqv
      exact (hwq (hwqB ▸ rfl)).elim
    · exact hwA
  have hwr : w.1 ≠ r := by
    intro h
    apply hw
    simp only [Finset.mem_singleton]
    apply Subtype.ext
    exact h
  let F : V → Bool := fun x ↦ if hx : x ∈ B then f ⟨x, hx⟩ else false
  let C : Finset V := A.filter fun x ↦ x ≠ r ∧ F x = f w
  have hFw : F w.1 = f w := by
    unfold F
    rw [dif_pos w.property]
  have hwC : w.1 ∈ C := by simp [C, hwA, hwr, hFw]
  have hCside : BoundarySide g C r := by
    refine ⟨⟨w.1, hwC⟩, ?_, ?_⟩
    · simp [C]
    · intro x hxC y hxy
      obtain ⟨hxA, hxr, hxF⟩ := Finset.mem_filter.mp hxC
      rcases hmin.1.2.2 hxA hxy with hyA | hyqv
      · by_cases hyr : y = r
        · exact Or.inr hyr
        · left
          apply Finset.mem_filter.mpr
          refine ⟨hyA, hyr, ?_⟩
          have hxB : x ∈ B := Finset.mem_insert_of_mem hxA
          have hyB : y ∈ B := Finset.mem_insert_of_mem hyA
          have hxsurv : (⟨x, hxB⟩ : {z : V // z ∈ B}) ∉
              ({rB} : Finset {z : V // z ∈ B}) := by
            simp only [Finset.mem_singleton]
            intro heq
            exact hxr (congrArg Subtype.val heq)
          have hysurv : (⟨y, hyB⟩ : {z : V // z ∈ B}) ∉
              ({rB} : Finset {z : V // z ∈ B}) := by
            simp only [Finset.mem_singleton]
            intro heq
            exact hyr (congrArg Subtype.val heq)
          have heq := hedge ⟨x, hxB⟩ hxsurv ⟨y, hyB⟩ hysurv hxy
          have hFx : F x = f ⟨x, hxB⟩ := by simp [F, hxB]
          have hFy : F y = f ⟨y, hyB⟩ := by simp [F, hyB]
          exact hFy.trans (heq.symm.trans (hFx.symm.trans hxF))
      · subst y
        have hxB : x ∈ B := Finset.mem_insert_of_mem hxA
        have hxsurv : (⟨x, hxB⟩ : {z : V // z ∈ B}) ∉
            ({rB} : Finset {z : V // z ∈ B}) := by
          simp only [Finset.mem_singleton]
          intro heq
          exact hxr (congrArg Subtype.val heq)
        have heq := hedge ⟨x, hxB⟩ hxsurv qB hqsurv hxy
        have hFx : F x = f ⟨x, hxB⟩ := by simp [F, hxB]
        have : f w = f qB := hxF.symm.trans (hFx.trans heq)
        exact (hwq this).elim
  have hcardle := hmin.2 hCside
  have hCsub : C ⊂ A := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro hAC
    have hrC := hAC hrA
    exact (Finset.mem_filter.mp hrC).2.1 rfl
  exact (Nat.not_le_of_lt (Finset.card_lt_card hCsub)) hcardle

omit [Fintype V] in
/-- A boundary side in a connected symmetric graph has an edge to its boundary vertex. -/
theorem BoundarySide.exists_adj_boundary
    (hsymm : Symmetric g) (hconnected : ConnectedAway g ∅)
    {A : Finset V} {q : V} (hside : BoundarySide g A q) :
    ∃ a ∈ A, g a q := by
  classical
  obtain ⟨a, haA⟩ := hside.1
  by_contra hnone
  push_neg at hnone
  let f : V → Bool := fun x ↦ decide (x ∈ A)
  have hedge : ∀ u ∉ (∅ : Finset V), ∀ v ∉ (∅ : Finset V), g u v → f u = f v := by
    intro u _ v _ huv
    by_cases huA : u ∈ A
    · rcases hside.2.2 huA huv with hvA | hvq
      · simp [f, huA, hvA]
      · subst v
        exact (hnone u huA huv).elim
    · by_cases hvA : v ∈ A
      · rcases hside.2.2 hvA (hsymm huv) with huA' | huq
        · exact (huA huA').elim
        · subst u
          exact (hnone v hvA (hsymm huv)).elim
      · simp [f, huA, hvA]
  have heq := hconnected f hedge a (by simp) q (by simp)
  simp [f, haA, hside.2.1] at heq

omit [Fintype V] in
/-- A minimum boundary side induces a 2-connected graph with its boundary vertex. -/
theorem MinimumBoundarySide.twoConnected_induced
    (hsymm : Symmetric g) (hconnected : ConnectedAway g ∅)
    {A : Finset V} {q : V} (hmin : MinimumBoundarySide g A q) :
    TwoConnected (inducedRel g (insert q A)) := by
  classical
  let B := insert q A
  let qB : {x : V // x ∈ B} := ⟨q, Finset.mem_insert_self q A⟩
  obtain ⟨a, haA, haq⟩ := hmin.1.exists_adj_boundary hsymm hconnected
  let aB : {x : V // x ∈ B} := ⟨a, Finset.mem_insert_of_mem haA⟩
  intro D hDcard
  by_cases hDempty : D = ∅
  · subst D
    intro f hedge u _ v _
    have hdel := hmin.connectedAway_delete_boundary
    have hrestrict :
        ∀ x ∉ ({qB} : Finset {z : V // z ∈ B}),
          ∀ y ∉ ({qB} : Finset {z : V // z ∈ B}),
            inducedRel g B x y → f x = f y := by
      intro x _ y _ hxy
      exact hedge x (by simp) y (by simp) hxy
    have haNot : aB ∉ ({qB} : Finset {z : V // z ∈ B}) := by
      simp only [Finset.mem_singleton]
      intro heq
      have haqv : a = q := congrArg Subtype.val heq
      exact hmin.1.2.1 (haqv ▸ haA)
    have edgeEq : f aB = f qB := hedge aB (by simp) qB (by simp) haq
    have toBoundary (w : {x : V // x ∈ B}) : f w = f qB := by
      by_cases hwq : w = qB
      · exact congrArg f hwq
      · have hwNot : w ∉ ({qB} : Finset {z : V // z ∈ B}) := by simpa
        exact (hdel f hrestrict w hwNot aB haNot).trans edgeEq
    exact (toBoundary u).trans (toBoundary v).symm
  · have hDone : ∃ r, D = {r} := by
      have hpos : 0 < D.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hDempty)
      have hone : D.card = 1 := by omega
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hone
      exact ⟨r, rfl⟩
    obtain ⟨r, rfl⟩ := hDone
    let rV : V := r.1
    rcases Finset.mem_insert.mp r.property with hrq | hrA
    · have hr : r = qB := by
        apply Subtype.ext
        exact hrq
      rw [hr]
      exact hmin.connectedAway_delete_boundary
    · have hr : r = (⟨rV, Finset.mem_insert_of_mem hrA⟩ : {x : V // x ∈ B}) := by
        apply Subtype.ext
        rfl
      rw [hr]
      exact hmin.connectedAway_delete_mem hrA

omit [Fintype V] in
/-- Deletion of the pair preserves connectivity in the full graph. -/
theorem BoundarySide.connectedAway_delete_pair
    (hsymm : Symmetric g) (hconnected : ConnectedAway g ∅)
    {A : Finset V} {q x y : V} (hside : BoundarySide g A q)
    (hxA : x ∈ A) (hyA : y ∈ A)
    (hlocal :
      let B := insert q A
      let xB : {v : V // v ∈ B} := ⟨x, Finset.mem_insert_of_mem hxA⟩
      let yB : {v : V // v ∈ B} := ⟨y, Finset.mem_insert_of_mem hyA⟩
      ConnectedAway (inducedRel g B) {xB, yB}) :
    ConnectedAway g {x, y} := by
  classical
  let B := insert q A
  let xB : {v : V // v ∈ B} := ⟨x, Finset.mem_insert_of_mem hxA⟩
  let yB : {v : V // v ∈ B} := ⟨y, Finset.mem_insert_of_mem hyA⟩
  let qB : {v : V // v ∈ B} := ⟨q, Finset.mem_insert_self q A⟩
  dsimp only at hlocal
  have hxq : x ≠ q := fun h ↦ hside.2.1 (h ▸ hxA)
  have hyq : y ≠ q := fun h ↦ hside.2.1 (h ▸ hyA)
  intro f hf u hu v hv
  let F : V → Bool := fun w ↦ if w = x ∨ w = y then f q else f w
  have hsurvive_eq (w : V) (hwA : w ∈ A)
      (hwx : w ≠ x) (hwy : w ≠ y) : f w = f q := by
    have hwB : w ∈ B := Finset.mem_insert_of_mem hwA
    have hwNot : (⟨w, hwB⟩ : {z : V // z ∈ B}) ∉ ({xB, yB} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hwx (congrArg Subtype.val h)
      · exact hwy (congrArg Subtype.val h)
    have hqNot : qB ∉ ({xB, yB} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hxq (congrArg Subtype.val h).symm
      · exact hyq (congrArg Subtype.val h).symm
    have outside (t : {z : V // z ∈ B})
        (ht : t ∉ ({xB, yB} : Finset _)) : t.1 ∉ ({x, y} : Finset V) := by
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      apply ht
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hmem with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    apply hlocal (fun t ↦ f t)
      (fun a ha b hb hab ↦ hf a (outside a ha) b (outside b hb) hab)
      ⟨w, hwB⟩ hwNot qB hqNot
  have hFedge : ∀ a ∉ (∅ : Finset V), ∀ b ∉ (∅ : Finset V),
      g a b → F a = F b := by
    intro a _ b _ hab
    by_cases hax : a = x ∨ a = y
    · have haA : a ∈ A := hax.elim (fun h ↦ h ▸ hxA) (fun h ↦ h ▸ hyA)
      rcases hside.2.2 haA hab with hbA | hbq
      · by_cases hbx : b = x ∨ b = y
        · simp [F, hax, hbx]
        · have hfbq := hsurvive_eq b hbA (fun h ↦ hbx (Or.inl h))
            (fun h ↦ hbx (Or.inr h))
          simp [F, hax, hbx, hfbq]
      · subst b
        simp [F, hax, hxq, hyq]
    · by_cases hbx : b = x ∨ b = y
      · have hbA : b ∈ A := hbx.elim (fun h ↦ h ▸ hxA) (fun h ↦ h ▸ hyA)
        rcases hside.2.2 hbA (hsymm hab) with haA | haq
        · have hfaq := hsurvive_eq a haA (fun h ↦ hax (Or.inl h))
              (fun h ↦ hax (Or.inr h))
          simp [F, hax, hbx, hfaq]
        · subst a
          simp [F, hbx, hxq, hyq]
      · simpa [F, hax, hbx] using hf a (by simp [hax]) b (by simp [hbx]) hab
  have hune : ¬(u = x ∨ u = y) := by
    intro h
    exact hu (by simpa using h)
  have hvne : ¬(v = x ∨ v = y) := by
    intro h
    exact hv (by simpa using h)
  have hFu : F u = f u := by simp [F, hune]
  have hFv : F v = f v := by simp [F, hvne]
  exact hFu.symm.trans ((hconnected F hFedge u (by simp) v (by simp)).trans hFv)

/-- A 2-connected induced graph on all vertices is the initial 2-connected graph. -/
theorem twoConnected_of_induced_eq_univ
    {A : Finset V} {q : V} (hB : insert q A = Finset.univ)
    (htwo : TwoConnected (inducedRel g (insert q A))) :
    TwoConnected g := by
  classical
  let B := insert q A
  let emb : V ↪ {v : V // v ∈ B} :=
    ⟨fun v ↦ ⟨v, by change v ∈ insert q A; rw [hB]; exact Finset.mem_univ v⟩,
      fun _ _ h ↦ congrArg Subtype.val h⟩
  intro D hDcard f hf u hu v hv
  let D' : Finset {v : V // v ∈ B} := D.map emb
  have hD'card : D'.card ≤ 1 := by
    rw [Finset.card_map]
    exact hDcard
  have outside (w : V) (hw : w ∉ D) : emb w ∉ D' := by
    simp [D', emb, hw]
  have hedge : ∀ a ∉ D', ∀ b ∉ D', inducedRel g B a b →
      f a = f b := by
    intro a ha b hb hab
    apply hf a
    · intro haD
      apply ha
      exact Finset.mem_map.mpr ⟨a.1, haD, by apply Subtype.ext; rfl⟩
    · intro hbD
      apply hb
      exact Finset.mem_map.mpr ⟨b.1, hbD, by apply Subtype.ext; rfl⟩
    · exact hab
  exact htwo D' hD'card (fun w ↦ f w) hedge (emb u) (outside u hu)
    (emb v) (outside v hv)

/-- A connected graph that is not 2-connected has a proper minimum boundary side. -/
theorem exists_proper_minimum_boundarySide
    (hcard : 2 ≤ Fintype.card V)
    (hsymm : Symmetric g) (hconnected : ConnectedAway g ∅)
    (hnottwo : ¬TwoConnected g) :
    ∃ A q, MinimumBoundarySide g A q ∧ ∃ o, o ∉ insert q A := by
  classical
  obtain ⟨A, q, hmin⟩ := exists_minimum_boundarySide (g := g) hcard
  refine ⟨A, q, hmin, ?_⟩
  by_contra hnone
  push_neg at hnone
  have hB : insert q A = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    exact hnone v
  apply hnottwo
  exact twoConnected_of_induced_eq_univ hB
    (hmin.twoConnected_induced hsymm hconnected)

end CycleMidpoint
