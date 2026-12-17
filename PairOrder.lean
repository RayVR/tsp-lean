import PairCycle
import SelectedCutTours

namespace PairCycle
open TSPRealTours

section CutDefinitions

variable {I : Type*}

/-- Cut indicator for the single column `{i} × Bool`. -/
def pairCut [DecidableEq I] (i : I) (v : I × Bool) : Bool :=
  decide (v.1 = i)

/-- Cut indicator for the union of two columns `{i, j} × Bool`. -/
def unionCut [DecidableEq I] (i j : I) (v : I × Bool) : Bool :=
  decide (v.1 = i ∨ v.1 = j)

end CutDefinitions

section TourArcHelpers

variable {V : Type*}

private theorem isColumnOrder_iff_isTour (r : V) (l : List V) :
    IsColumnOrder (r :: l) ↔ IsTour r l := by
  constructor
  · rintro ⟨_, hnd, hmem⟩
    rcases List.nodup_cons.mp hnd with ⟨hr, hl⟩
    exact ⟨hl, hr, fun v => List.mem_cons.mp (hmem v)⟩
  · rintro ⟨hl, hr, hmem⟩
    exact ⟨List.cons_ne_nil r l, List.nodup_cons.mpr ⟨hr, hl⟩,
      fun v => List.mem_cons.mpr (hmem v)⟩

private theorem isColumnOrder_reverse {cols : List V} (h : IsColumnOrder cols) :
    IsColumnOrder cols.reverse := by
  rcases h with ⟨hne, hnd, hmem⟩
  exact ⟨by simpa using hne, List.nodup_reverse.mpr hnd,
    fun v => List.mem_reverse.mpr (hmem v)⟩

private theorem length_eq_card_of_isColumnOrder [Fintype V] {cols : List V}
    (h : IsColumnOrder cols) : cols.length = Fintype.card V := by
  classical
  have hfin : cols.toFinset = Finset.univ := by
    ext v
    simp [h.2.2 v]
  rw [← List.toFinset_card_of_nodup h.2.1, hfin, Finset.card_univ]

private theorem perm_of_isCyclicRotation {l₁ l₂ : List V}
    (h : IsCyclicRotation l₁ l₂) : l₁.Perm l₂ := by
  rcases h with ⟨p, q, rfl, rfl⟩
  exact List.perm_append_comm

private theorem isTour_of_isCyclicRotation {a b : V} {xs ys : List V}
    (ht : IsTour a xs) (h : IsCyclicRotation (a :: xs) (b :: ys)) :
    IsTour b ys := by
  have hp : (a :: xs).Perm (b :: ys) := perm_of_isCyclicRotation h
  have hnd : (b :: ys).Nodup := hp.nodup_iff.mp (List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩)
  rcases List.nodup_cons.mp hnd with ⟨hb, hys⟩
  refine ⟨hys, hb, fun v => ?_⟩
  exact List.mem_cons.mp (hp.mem_iff.mp (List.mem_cons.mpr (ht.2.2 v)))

private theorem exists_isCyclicRotation_start {a : V} {xs : List V} (b : V)
    (hb : b ∈ a :: xs) : ∃ ys : List V, IsCyclicRotation (a :: xs) (b :: ys) := by
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact ⟨xs, IsCyclicRotation.refl _⟩
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem hb'
    exact ⟨q ++ a :: p, a :: p, b :: q, rfl, rfl⟩

private theorem arcs_perm_of_isCyclicRotation {a b : V} {xs ys : List V}
    (h : IsCyclicRotation (a :: xs) (b :: ys)) :
    (SelectedCutTours.arcs a xs a).Perm (SelectedCutTours.arcs b ys b) := by
  rcases h with ⟨p, q, hp, hq⟩
  cases p with
  | nil =>
    simp only [List.nil_append, List.append_nil] at hp hq
    have heq : a :: xs = b :: ys := hp.trans hq.symm
    cases heq
    exact List.Perm.refl _
  | cons a' p' =>
    cases q with
    | nil =>
      simp only [List.nil_append, List.append_nil] at hp hq
      have heq : a :: xs = b :: ys := hp.trans hq.symm
      cases heq
      exact List.Perm.refl _
    | cons b' q' =>
      simp only [List.cons_append, List.cons.injEq] at hp hq
      rcases hp with ⟨rfl, rfl⟩
      rcases hq with ⟨rfl, rfl⟩
      rw [SelectedCutTours.arcs_split, SelectedCutTours.arcs_split]
      exact List.perm_append_comm

private theorem arcs_reverse_eq (a z : V) (l : List V) :
    SelectedCutTours.arcs z l.reverse a =
      ((SelectedCutTours.arcs a l z).map Prod.swap).reverse := by
  induction l generalizing a with
  | nil =>
    simp [SelectedCutTours.arcs]
  | cons x l ih =>
    rw [List.reverse_cons, SelectedCutTours.arcs_split z x a l.reverse [],
      ih x, SelectedCutTours.arcs_cons, List.map_cons, List.reverse_cons]
    rfl

private theorem mem_arcs_reverse {a b : V} {xs ys : List V}
    (h : b :: ys = (a :: xs).reverse) (u v : V) :
    (u, v) ∈ SelectedCutTours.arcs b ys b ↔ (v, u) ∈ SelectedCutTours.arcs a xs a := by
  have hrot : IsCyclicRotation (b :: ys) (a :: xs.reverse) := by
    refine ⟨xs.reverse, [a], ?_, rfl⟩
    simpa [List.reverse_cons] using h
  have hperm := arcs_perm_of_isCyclicRotation hrot
  rw [hperm.mem_iff, arcs_reverse_eq, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, heq⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact hxy
  · intro hvu
    exact ⟨(v, u), hvu, rfl⟩

private theorem arcs_ne_of_isTour {a : V} {xs : List V}
    (ht : IsTour a xs) (hne : xs ≠ []) {u v : V}
    (he : (u, v) ∈ SelectedCutTours.arcs a xs a) : u ≠ v := by
  obtain ⟨ys, hrot⟩ := exists_isCyclicRotation_start u (List.mem_cons.mpr (ht.2.2 u))
  have ht' : IsTour u ys := isTour_of_isCyclicRotation ht hrot
  have hlen : ys.length = xs.length := by
    have hl := (perm_of_isCyclicRotation hrot).length_eq
    simpa using hl.symm
  cases ys with
  | nil =>
    exact (hne (List.eq_nil_of_length_eq_zero hlen.symm)).elim
  | cons w ws =>
    have he' : (u, v) ∈ SelectedCutTours.arcs u (w :: ws) u :=
      (arcs_perm_of_isCyclicRotation hrot).mem_iff.mp he
    have heq : (u, v) = (u, w) :=
      List.inj_on_of_nodup_map (SelectedCutTours.arcs_nodup ht').1 he' (by simp) rfl
    rcases Prod.mk.inj heq with ⟨_, rfl⟩
    intro huv
    subst huv
    exact ht'.2.1 (by simp)

private theorem arcs_consecutive_ne {a : V} {xs : List V}
    (ht : IsTour a xs) (hlen : 3 ≤ (a :: xs).length) {u v w : V}
    (h1 : (u, v) ∈ SelectedCutTours.arcs a xs a)
    (h2 : (v, w) ∈ SelectedCutTours.arcs a xs a) : u ≠ w := by
  obtain ⟨ys, hrot⟩ := exists_isCyclicRotation_start u (List.mem_cons.mpr (ht.2.2 u))
  have ht' : IsTour u ys := isTour_of_isCyclicRotation ht hrot
  have hlen' : 3 ≤ (u :: ys).length := by
    rwa [← (perm_of_isCyclicRotation hrot).length_eq]
  cases ys with
  | nil => simp at hlen'
  | cons y₁ rest =>
    cases rest with
    | nil => simp at hlen'
    | cons y₂ tl =>
      have hperm := arcs_perm_of_isCyclicRotation hrot
      have h1' : (u, v) ∈ SelectedCutTours.arcs u (y₁ :: y₂ :: tl) u := hperm.mem_iff.mp h1
      have h2' : (v, w) ∈ SelectedCutTours.arcs u (y₁ :: y₂ :: tl) u := hperm.mem_iff.mp h2
      have hnd := (SelectedCutTours.arcs_nodup ht').1
      have hv : (u, v) = (u, y₁) := List.inj_on_of_nodup_map hnd h1' (by simp) rfl
      rcases Prod.mk.inj hv with ⟨_, rfl⟩
      have hw : (v, w) = (v, y₂) := List.inj_on_of_nodup_map hnd h2' (by simp) rfl
      rcases Prod.mk.inj hw with ⟨_, rfl⟩
      intro huw
      subst huw
      exact ht'.2.1 (by simp)

private theorem eq_of_arcs_subset_nodup {A : List (V × V)}
    (hnd : (A.map Prod.fst).Nodup) :
    ∀ {u z₁ z₂ : V} {p q : List V},
      p.length = q.length →
      (∀ e ∈ SelectedCutTours.arcs u p z₁, e ∈ A) →
      (∀ e ∈ SelectedCutTours.arcs u q z₂, e ∈ A) →
      p = q := by
  intro u z₁ z₂ p
  induction p generalizing u with
  | nil =>
    intro q hlen _ _
    cases q with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x p' ih =>
    intro q hlen hp hq
    cases q with
    | nil => simp at hlen
    | cons y q' =>
      have hx : (u, x) ∈ A := hp (u, x) (by simp)
      have hy : (u, y) ∈ A := hq (u, y) (by simp)
      have hxy : (u, x) = (u, y) := List.inj_on_of_nodup_map hnd hx hy rfl
      rcases Prod.mk.inj hxy with ⟨_, rfl⟩
      refine congrArg (List.cons x) (ih (u := x) (by simpa using hlen) ?_ ?_)
      · intro e he
        exact hp e (by simp [he])
      · intro e he
        exact hq e (by simp [he])

/-- Two Hamiltonian tours are cyclic rotations when the arcs of one lie in the other. -/
theorem isCyclicRotation_of_arcs_subset {a b : V} {xs ys : List V}
    (ha : IsTour a xs) (hb : IsTour b ys)
    (hsub : ∀ e ∈ SelectedCutTours.arcs b ys b, e ∈ SelectedCutTours.arcs a xs a) :
    IsCyclicRotation (a :: xs) (b :: ys) := by
  obtain ⟨xs', hrot⟩ := exists_isCyclicRotation_start b (List.mem_cons.mpr (ha.2.2 b))
  have ha' : IsTour b xs' := isTour_of_isCyclicRotation ha hrot
  have hperm := arcs_perm_of_isCyclicRotation hrot
  have hsub' : ∀ e ∈ SelectedCutTours.arcs b ys b, e ∈ SelectedCutTours.arcs b xs' b :=
    fun e he => hperm.mem_iff.mp (hsub e he)
  have hnd1 : (b :: xs').Nodup := List.nodup_cons.mpr ⟨ha'.2.1, ha'.1⟩
  have hnd2 : (b :: ys).Nodup := List.nodup_cons.mpr ⟨hb.2.1, hb.1⟩
  have hlistPerm : (b :: xs').Perm (b :: ys) :=
    (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun v =>
      ⟨fun _ => List.mem_cons.mpr (hb.2.2 v), fun _ => List.mem_cons.mpr (ha'.2.2 v)⟩
  have hlen : xs'.length = ys.length := by
    have hl := hlistPerm.length_eq
    simpa using hl
  have heq : xs' = ys :=
    eq_of_arcs_subset_nodup (SelectedCutTours.arcs_nodup ha').1 hlen (fun _ h => h) hsub'
  simpa [heq] using hrot

end TourArcHelpers

section CountingHelpers

private theorem crossing_eq_countP {V : Type*} (s : V → Bool) (a : V) (l : List V) (z : V) :
    SelectedCutTours.crossing s a l z =
      (SelectedCutTours.arcs a l z).countP (fun e => s e.1 != s e.2) := by
  induction l generalizing a with
  | nil =>
    simp [SelectedCutTours.crossing, SelectedCutTours.arcs]
  | cons b l ih =>
    simp [SelectedCutTours.crossing, SelectedCutTours.arcs_cons, List.countP_cons, ih, Nat.add_comm]

private theorem countP_add_of_disjoint {α : Type*} (L : List α) (p q r : α → Bool)
    (h : ∀ x ∈ L, (if p x then 1 else 0) = (if q x then 1 else 0) + (if r x then 1 else 0)) :
    L.countP p = L.countP q + L.countP r := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := h x (by simp)
    have hL := ih (fun y hy => h y (by simp [hy]))
    simp only [List.countP_cons]
    split_ifs at hx ⊢ <;> omega

private theorem countP_union_identity {α : Type*} (L : List α) (p₁ p₂ q r : α → Bool)
    (h : ∀ x ∈ L,
      (if p₁ x then 1 else 0) + (if p₂ x then 1 else 0) =
        (if q x then 1 else 0) + 2 * (if r x then 1 else 0)) :
    L.countP p₁ + L.countP p₂ = L.countP q + 2 * L.countP r := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := h x (by simp)
    have hL := ih (fun y hy => h y (by simp [hy]))
    simp only [List.countP_cons]
    split_ifs at hx ⊢ <;> omega

private theorem countP_col_eq_two {I : Type*} [DecidableEq I]
    {L : List (I × Bool)} (hnd : L.Nodup) (hall : ∀ v : I × Bool, v ∈ L) (i : I) :
    L.countP (fun v => decide (v.1 = i)) = 2 := by
  have hpart := countP_add_of_disjoint L
    (fun v => decide (v.1 = i))
    (fun v => decide (v = (i, false)))
    (fun v => decide (v = (i, true)))
    (by
      intro v _
      rcases v with ⟨j, b⟩
      cases b <;> by_cases hji : j = i <;> simp [hji])
  have one (v : I × Bool) : L.countP (fun x => decide (x = v)) = 1 := by
    simpa only [List.count_eq_countP] using List.count_eq_one_of_mem hnd (hall v)
  rw [hpart, one, one]

private theorem arcs_countP_fst_col {I : Type*} [DecidableEq I]
    {a : I × Bool} {xs : List (I × Bool)} (ht : IsTour a xs) (i : I) :
    (SelectedCutTours.arcs a xs a).countP (fun e => decide (e.1.1 = i)) = 2 := by
  have hmap : (SelectedCutTours.arcs a xs a).map Prod.fst = a :: xs := by
    unfold SelectedCutTours.arcs
    exact List.map_fst_zip (by simp)
  have hnd : (a :: xs).Nodup := List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩
  have hall : ∀ v : I × Bool, v ∈ a :: xs := fun v => List.mem_cons.mpr (ht.2.2 v)
  have hcp := List.countP_map (p := fun v : I × Bool => decide (v.1 = i))
    (f := Prod.fst) (l := SelectedCutTours.arcs a xs a)
  rw [hmap] at hcp
  simpa [Function.comp_def, hcp] using countP_col_eq_two hnd hall i

private theorem arcs_countP_snd_col {I : Type*} [DecidableEq I]
    {a : I × Bool} {xs : List (I × Bool)} (ht : IsTour a xs) (i : I) :
    (SelectedCutTours.arcs a xs a).countP (fun e => decide (e.2.1 = i)) = 2 := by
  have hmap : (SelectedCutTours.arcs a xs a).map Prod.snd = xs ++ [a] := by
    unfold SelectedCutTours.arcs
    exact List.map_snd_zip (by simp)
  have hnd : (xs ++ [a]).Nodup := by
    rw [List.nodup_append_comm]
    exact List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩
  have hall : ∀ v : I × Bool, v ∈ xs ++ [a] := by
    intro v
    rcases ht.2.2 v with rfl | hv
    · simp
    · simp [hv]
  have hcp := List.countP_map (p := fun v : I × Bool => decide (v.1 = i))
    (f := Prod.snd) (l := SelectedCutTours.arcs a xs a)
  rw [hmap] at hcp
  simpa [Function.comp_def, hcp] using countP_col_eq_two hnd hall i

end CountingHelpers

section QNodeCertification

variable {I : Type*}

private theorem intra_col_count_eq_one [DecidableEq I]
    {a : I × Bool} {xs : List (I × Bool)} (ht : IsTour a xs) (i : I)
    (hcross : SelectedCutTours.crossing (pairCut i) a xs a = 2) :
    (SelectedCutTours.arcs a xs a).countP (fun e => decide (e.1.1 = i ∧ e.2.1 = i)) = 1 := by
  set A := SelectedCutTours.arcs a xs a
  have hfst := arcs_countP_fst_col ht i
  have hsnd := arcs_countP_snd_col ht i
  have hout := countP_add_of_disjoint A
    (fun e => decide (e.1.1 = i))
    (fun e => decide (e.1.1 = i ∧ e.2.1 = i))
    (fun e => decide (e.1.1 = i ∧ e.2.1 ≠ i))
    (by
      intro e _
      by_cases h1 : e.1.1 = i <;> by_cases h2 : e.2.1 = i <;> simp [h1, h2])
  have hin := countP_add_of_disjoint A
    (fun e => decide (e.2.1 = i))
    (fun e => decide (e.1.1 = i ∧ e.2.1 = i))
    (fun e => decide (e.1.1 ≠ i ∧ e.2.1 = i))
    (by
      intro e _
      by_cases h1 : e.1.1 = i <;> by_cases h2 : e.2.1 = i <;> simp [h1, h2])
  have hcr := countP_add_of_disjoint A
    (fun e => pairCut i e.1 != pairCut i e.2)
    (fun e => decide (e.1.1 = i ∧ e.2.1 ≠ i))
    (fun e => decide (e.1.1 ≠ i ∧ e.2.1 = i))
    (by
      intro e _
      by_cases h1 : e.1.1 = i <;> by_cases h2 : e.2.1 = i <;> simp [pairCut, h1, h2])
  rw [crossing_eq_countP] at hcross
  unfold A at *
  omega

private theorem exists_between_arc [DecidableEq I]
    {a : I × Bool} {xs : List (I × Bool)}
    {i j : I} (hij : i ≠ j)
    (hi : SelectedCutTours.crossing (pairCut i) a xs a = 2)
    (hj : SelectedCutTours.crossing (pairCut j) a xs a = 2)
    (hu : SelectedCutTours.crossing (unionCut i j) a xs a = 2) :
    ∃ e ∈ SelectedCutTours.arcs a xs a,
      (e.1.1 = i ∧ e.2.1 = j) ∨ (e.1.1 = j ∧ e.2.1 = i) := by
  set A := SelectedCutTours.arcs a xs a
  have hid := countP_union_identity A
    (fun e => pairCut i e.1 != pairCut i e.2)
    (fun e => pairCut j e.1 != pairCut j e.2)
    (fun e => unionCut i j e.1 != unionCut i j e.2)
    (fun e => decide ((e.1.1 = i ∧ e.2.1 = j) ∨ (e.1.1 = j ∧ e.2.1 = i)))
    (by
      intro e _
      by_cases h1 : e.1.1 = i <;> by_cases h2 : e.1.1 = j <;>
        by_cases h3 : e.2.1 = i <;> by_cases h4 : e.2.1 = j <;>
        simp_all [pairCut, unionCut])
  rw [crossing_eq_countP] at hi hj hu
  unfold A at hid
  have hpos : 0 < A.countP
      (fun e => decide ((e.1.1 = i ∧ e.2.1 = j) ∨ (e.1.1 = j ∧ e.2.1 = i))) := by
    unfold A
    omega
  obtain ⟨e, he, hpred⟩ := List.countP_pos_iff.mp hpos
  exact ⟨e, he, decide_eq_true_eq.mp hpred⟩

private theorem prop_along_arcs {E : List (I × I)} {P : I → I → Prop}
    (hstep : ∀ u v w, (u, v) ∈ E → (v, w) ∈ E → P u v → P v w) :
    ∀ {u v z : I} {m : List I},
      (∀ e ∈ SelectedCutTours.arcs u (v :: m) z, e ∈ E) →
      P u v →
      ∀ e ∈ SelectedCutTours.arcs u (v :: m) z, P e.1 e.2 := by
  intro u v z m
  induction m generalizing u v with
  | nil =>
    intro hsub huv e he
    have huvE : (u, v) ∈ E := hsub (u, v) (by simp)
    have hvzE : (v, z) ∈ E := hsub (v, z) (by simp)
    simp only [SelectedCutTours.arcs_cons, SelectedCutTours.arcs_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact huv
    · exact hstep u v z huvE hvzE huv
  | cons w m ih =>
    intro hsub huv e he
    have huvE : (u, v) ∈ E := hsub (u, v) (by simp)
    have hvwE : (v, w) ∈ E := hsub (v, w) (by simp)
    have hvw : P v w := hstep u v w huvE hvwE huv
    rw [SelectedCutTours.arcs_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact huv
    · exact ih (fun f hf => hsub f (List.mem_cons_of_mem _ hf)) hvw e he'

private theorem mem_arcs_oriented_open {A : List ((I × Bool) × (I × Bool))}
    (σ : I → Bool)
    (hintra : ∀ i : I, ((i, σ i), (i, !(σ i))) ∈ A) :
    ∀ {u z : I} {m : List I},
      (∀ p q, (p, q) ∈ SelectedCutTours.arcs u m z → ((p, !(σ p)), (q, σ q)) ∈ A) →
      ∀ e ∈ SelectedCutTours.arcs (u, !(σ u)) (orientedVertices m σ) (z, σ z), e ∈ A := by
  intro u z m
  induction m generalizing u with
  | nil =>
    intro hstep e he
    simp only [orientedVertices_nil, SelectedCutTours.arcs_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact hstep u z (by simp)
  | cons v m ih =>
    intro hstep e he
    simp only [orientedVertices_cons, SelectedCutTours.arcs_cons, List.mem_cons] at he
    rcases he with rfl | rfl | he'
    · exact hstep u v (by simp)
    · exact hintra v
    · exact ih (fun p q hpq => hstep p q (by simp [hpq])) e he'

private theorem mem_arcs_oriented_closed {A : List ((I × Bool) × (I × Bool))}
    (i₀ : I) (rest : List I) (σ : I → Bool)
    (hintra : ∀ i : I, ((i, σ i), (i, !(σ i))) ∈ A)
    (hstep : ∀ u v, (u, v) ∈ SelectedCutTours.arcs i₀ rest i₀ → ((u, !(σ u)), (v, σ v)) ∈ A) :
    ∀ e ∈ SelectedCutTours.arcs (orientedAnchor i₀ σ) (orientedTail i₀ rest σ)
      (orientedAnchor i₀ σ), e ∈ A := by
  intro e he
  unfold orientedAnchor orientedTail at he
  rw [SelectedCutTours.arcs_cons, List.mem_cons] at he
  rcases he with rfl | he'
  · exact hintra i₀
  · exact mem_arcs_oriented_open σ hintra hstep e he'

/-- The cycle has three or more columns. Each column and each adjacent union has two crossings.
Only rotation and reversal can change the specified order. -/
theorem isCompatibleTour_of_pair_and_union_crossings [Fintype I] [DecidableEq I]
    {r : I} {l : List I} (hord : IsColumnOrder (r :: l)) (hcard : 3 ≤ Fintype.card I)
    {a : I × Bool} {xs : List (I × Bool)} (ht : IsTour a xs)
    (hpair : ∀ i : I, SelectedCutTours.crossing (pairCut i) a xs a = 2)
    (hunion : ∀ i j : I, (i, j) ∈ SelectedCutTours.arcs r l r →
      SelectedCutTours.crossing (unionCut i j) a xs a = 2) :
    IsCompatibleTour (r :: l) a xs := by
  set A := SelectedCutTours.arcs a xs a
  set E := SelectedCutTours.arcs r l r
  have htI : IsTour r l := (isColumnOrder_iff_isTour r l).mp hord
  have hlenI : 3 ≤ (r :: l).length := by
    rw [length_eq_card_of_isColumnOrder hord]
    exact hcard
  have hxs_ne : xs ≠ [] := by
    intro hnil
    subst hnil
    have hmem := ht.2.2 (a.1, !a.2)
    rcases hmem with heq | hmem
    · have hb : (!a.2) = a.2 := (Prod.mk.inj heq).2
      cases h : a.2 <;> simp [h] at hb
    · simp at hmem
  have hex_intra : ∀ i : I, ∃ b : Bool, ((i, b), (i, !b)) ∈ A := by
    intro i
    have hcnt : A.countP (fun e => decide (e.1.1 = i ∧ e.2.1 = i)) = 1 :=
      intra_col_count_eq_one ht i (hpair i)
    have hpos : 0 < A.countP (fun e => decide (e.1.1 = i ∧ e.2.1 = i)) := by omega
    obtain ⟨⟨⟨u, b₁⟩, ⟨v, b₂⟩⟩, he, hpred⟩ := List.countP_pos_iff.mp hpos
    have hu : u = i ∧ v = i := of_decide_eq_true hpred
    obtain ⟨hu,hv⟩ := hu
    subst i
    subst v
    have hne : (u, b₁) ≠ (u, b₂) := arcs_ne_of_isTour ht hxs_ne he
    have hb : b₂ = !b₁ := by
      cases b₁ <;> cases b₂ <;> simp_all
    subst hb
    exact ⟨b₁, he⟩
  let σ : I → Bool := fun i => if ((i, false), (i, true)) ∈ A then false else true
  have hintra : ∀ i : I, ((i, σ i), (i, !(σ i))) ∈ A := by
    intro i
    dsimp only [σ]
    split_ifs with h
    · exact h
    · obtain ⟨b, hb⟩ := hex_intra i
      cases b with
      | false => exact (h hb).elim
      | true => exact hb
  have hinter_eq : ∀ {x y : I × Bool}, (x, y) ∈ A → x.1 ≠ y.1 →
      x = (x.1, !(σ x.1)) ∧ y = (y.1, σ y.1) := by
    intro x y hxy hne
    rcases x with ⟨u, bx⟩
    rcases y with ⟨v, by_⟩
    dsimp only at hne ⊢
    have hnd := SelectedCutTours.arcs_nodup ht
    constructor
    · by_cases hbx : bx = σ u
      · subst hbx
        have heq := List.inj_on_of_nodup_map hnd.1 hxy (hintra u) rfl
        have huv : v = u := (Prod.mk.inj (Prod.mk.inj heq).2).1
        exact (hne huv.symm).elim
      · cases h : σ u <;> cases bx <;> simp_all
    · by_cases hby : by_ = !(σ v)
      · subst hby
        have heq := List.inj_on_of_nodup_map hnd.2 hxy (hintra v) rfl
        have huv : u = v := (Prod.mk.inj (Prod.mk.inj heq).1).1
        exact (hne huv).elim
      · cases h : σ v <;> cases by_ <;> simp_all
  let Step : I → I → Prop := fun u v => ((u, !(σ u)), (v, σ v)) ∈ A
  have hfun : ∀ u v₁ v₂, Step u v₁ → Step u v₂ → v₁ = v₂ := by
    intro u v₁ v₂ h₁ h₂
    have heq := List.inj_on_of_nodup_map (SelectedCutTours.arcs_nodup ht).1 h₁ h₂ rfl
    exact (Prod.mk.inj (Prod.mk.inj heq).2).1
  have hinj : ∀ u₁ u₂ v, Step u₁ v → Step u₂ v → u₁ = u₂ := by
    intro u₁ u₂ v h₁ h₂
    have heq := List.inj_on_of_nodup_map (SelectedCutTours.arcs_nodup ht).2 h₁ h₂ rfl
    exact (Prod.mk.inj (Prod.mk.inj heq).1).1
  have hl_ne : l ≠ [] := by
    intro hnil
    subst hnil
    simp at hlenI
  have hcov : ∀ u v, (u, v) ∈ E → Step u v ∨ Step v u := by
    intro u v huv
    have huv_ne : u ≠ v := arcs_ne_of_isTour htI hl_ne huv
    obtain ⟨⟨x, y⟩, hxy, hdir⟩ := exists_between_arc huv_ne (hpair u) (hpair v) (hunion u v huv)
    rcases hdir with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hne : x.1 ≠ y.1 := by rw [hx, hy]; exact huv_ne
      obtain ⟨hx', hy'⟩ := hinter_eq hxy hne
      left
      dsimp only [Step]
      rw [hx] at hx'
      rw [hy] at hy'
      rw [← hx', ← hy']
      exact hxy
    · have hne : x.1 ≠ y.1 := by rw [hx, hy]; exact huv_ne.symm
      obtain ⟨hx', hy'⟩ := hinter_eq hxy hne
      right
      dsimp only [Step]
      rw [hx] at hx'
      rw [hy] at hy'
      rw [← hx', ← hy']
      exact hxy
  have hstep_fwd : ∀ u v w, (u, v) ∈ E → (v, w) ∈ E → Step u v → Step v w := by
    intro u v w huv hvw huv_s
    have huw : u ≠ w := arcs_consecutive_ne htI hlenI huv hvw
    rcases hcov v w hvw with h | h
    · exact h
    · exact (huw (hinj u w v huv_s h)).elim
  have hstep_bwd : ∀ u v w, (u, v) ∈ E → (v, w) ∈ E → Step v u → Step w v := by
    intro u v w huv hvw hvu_s
    have huw : u ≠ w := arcs_consecutive_ne htI hlenI huv hvw
    rcases hcov v w hvw with h | h
    · exact (huw (hfun v u w hvu_s h)).elim
    · exact h
  cases hl_eq : l with
  | nil => exact (hl_ne hl_eq).elim
  | cons c₁ rest =>
    have hrc₁ : (r, c₁) ∈ E := by
      simp [E, hl_eq]
    refine ⟨ht, σ, ?_⟩
    rcases hcov r c₁ hrc₁ with hfwd0 | hbwd0
    · have hfwd : ∀ u v, (u, v) ∈ SelectedCutTours.arcs r l r → Step u v := by
        intro u v huv
        have huv' : (u, v) ∈ SelectedCutTours.arcs r (c₁ :: rest) r := by
          simpa [hl_eq] using huv
        exact prop_along_arcs hstep_fwd (fun e he => by simpa [E, hl_eq] using he) hfwd0 (u, v) huv'
      have htO : IsTour (orientedAnchor r σ) (orientedTail r l σ) :=
        isTour_oriented r l σ hord
      have hsub := mem_arcs_oriented_closed r l σ hintra hfwd
      rw [← hl_eq]
      exact Or.inl (isCyclicRotation_of_arcs_subset ht htO hsub)
    · have hbwd : ∀ u v, (u, v) ∈ SelectedCutTours.arcs r l r → Step v u := by
        intro u v huv
        have huv' : (u, v) ∈ SelectedCutTours.arcs r (c₁ :: rest) r := by
          simpa [hl_eq] using huv
        exact prop_along_arcs (P := fun x y => Step y x) hstep_bwd
          (fun e he => by simpa [E, hl_eq] using he) hbwd0 (u, v) huv'
      cases hrev : (r :: l).reverse with
      | nil =>
        have hne : (r :: l).reverse ≠ [] := by simp
        exact (hne hrev).elim
      | cons r' l' =>
        have hord' : IsColumnOrder (r' :: l') := by
          rw [← hrev]
          exact isColumnOrder_reverse hord
        have hstep' : ∀ u v, (u, v) ∈ SelectedCutTours.arcs r' l' r' → Step u v := by
          intro u v huv
          have hvu : (v, u) ∈ SelectedCutTours.arcs r l r :=
            (mem_arcs_reverse hrev.symm u v).mp huv
          exact hbwd v u hvu
        have htO' : IsTour (orientedAnchor r' σ) (orientedTail r' l' σ) :=
          isTour_oriented r' l' σ hord'
        have hsub' := mem_arcs_oriented_closed r' l' σ hintra hstep'
        have hrot' : IsCyclicRotation (a :: xs) (orientedVertices (r' :: l') σ) :=
          isCyclicRotation_of_arcs_subset ht htO' hsub'
        rw [← hrev] at hrot'
        rw [← hl_eq]
        exact Or.inr hrot'

/-- Global optimality of `dpSolve` when an optimal tour satisfies the Q-node crossing conditions. -/
theorem dpSolve_global_optimal_of_crossings [Fintype I] [DecidableEq I]
    (c : (I × Bool) → (I × Bool) → ℝ) (hs : ∀ u v, c u v = c v u)
    {r : I} {l : List I} (hord : IsColumnOrder (r :: l)) (hcard : 3 ≤ Fintype.card I)
    (hopt : ∃ aOpt xsOpt,
      IsTour aOpt xsOpt ∧
      (∀ i : I, SelectedCutTours.crossing (pairCut i) aOpt xsOpt aOpt = 2) ∧
      (∀ i j : I, (i, j) ∈ SelectedCutTours.arcs r l r →
        SelectedCutTours.crossing (unionCut i j) aOpt xsOpt aOpt = 2) ∧
      ∀ a xs, IsTour a xs → pathCost c aOpt xsOpt aOpt ≤ pathCost c a xs a) :
    let res := dpSolve c r l
    IsTour (res.anchor r) (res.tail r l) ∧
    IsCompatibleTour (r :: l) (res.anchor r) (res.tail r l) ∧
    pathCost c (res.anchor r) (res.tail r l) (res.anchor r) = dpMinCost c r l ∧
    ∀ a xs, IsTour a xs →
      pathCost c (res.anchor r) (res.tail r l) (res.anchor r) ≤ pathCost c a xs a := by
  rcases hopt with ⟨aOpt, xsOpt, htOpt, hpair, hunion, hglobal⟩
  refine dpSolve_global_optimal c hs r l hord ⟨aOpt, xsOpt, ?_, hglobal⟩
  exact isCompatibleTour_of_pair_and_union_crossings hord hcard htOpt hpair hunion

end QNodeCertification

#print axioms isCyclicRotation_of_arcs_subset
#print axioms isCompatibleTour_of_pair_and_union_crossings
#print axioms dpSolve_global_optimal_of_crossings

end PairCycle
