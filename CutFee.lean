import BridgeExchange
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

/-!
# A cut bound for connection fees

Many crossing edges give a low-cost completion of a free edge set.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

variable {I E : Type} [Fintype I] [Nonempty I] [Fintype E] [DecidableEq E]

private def cutFeeGraph (ends : E → I × I) (X : Finset E) : SimpleGraph I :=
  SimpleGraph.fromRel fun i j ↦
    ∃ e ∈ X, ends e = (i, j) ∨ ends e = (j, i)

omit [Fintype I] [Nonempty I] [Fintype E] [DecidableEq E] in
private theorem cutFeeGraph_adj {ends : E → I × I} {X : Finset E} {i j : I}
    (hij : i ≠ j) :
    (cutFeeGraph ends X).Adj i j ↔
      ∃ e ∈ X, ends e = (i, j) ∨ ends e = (j, i) := by
  rw [cutFeeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rcases h with ⟨e, he, h | h⟩
      · exact ⟨e, he, Or.inr h⟩
      · exact ⟨e, he, Or.inl h⟩
  · exact fun h ↦ ⟨hij, Or.inl h⟩

omit [Fintype I] [Nonempty I] [Fintype E] [DecidableEq E] in
private theorem cutFee_connected_of_graph {ends : E → I × I} {X : Finset E}
    (hX : (cutFeeGraph ends X).Connected) : Connected ends X := by
  intro f hf i j
  obtain ⟨p⟩ := hX i j
  induction p with
  | nil => rfl
  | @cons a b d hab p ih =>
      obtain ⟨e, he, h | h⟩ := (cutFeeGraph_adj hab.ne).1 hab
      · have hh : f a = f b := by simpa [h] using hf e he
        exact hh.trans ih
      · have hh : f b = f a := by simpa [h] using hf e he
        exact hh.symm.trans ih

omit [Fintype I] [Fintype E] [DecidableEq E] in
private theorem cutFee_graph_of_connected {ends : E → I × I} {X : Finset E}
    (hX : Connected ends X) : (cutFeeGraph ends X).Connected := by
  classical
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, inferInstance⟩
  intro i j
  by_contra hreach
  let f : I → Bool := fun v ↦ decide ((cutFeeGraph ends X).Reachable i v)
  have hf (e : E) (he : e ∈ X) : f (ends e).1 = f (ends e).2 := by
    by_cases hloop : (ends e).1 = (ends e).2
    · rw [hloop]
    have hadj : (cutFeeGraph ends X).Adj (ends e).1 (ends e).2 :=
      (cutFeeGraph_adj hloop).2 ⟨e, he, Or.inl rfl⟩
    simp only [f, decide_eq_decide]
    exact ⟨fun h ↦ h.trans hadj.reachable,
      fun h ↦ h.trans hadj.symm.reachable⟩
  have hall := hX f hf i j
  have fi : f i = true := by
    simp only [f, decide_eq_true_eq]
    exact ⟨.nil⟩
  have fj : f j = false := by simp [f, hreach]
  rw [fi, fj] at hall
  exact Bool.noConfusion hall

private theorem cutFee_small_connected {Q A : Type} [Fintype Q] [Nonempty Q]
    [Fintype A] [DecidableEq A] (ends : A → Q × Q)
    (hall : Connected ends univ) :
    ∃ K : Finset A, Connected ends K ∧ K.card + 1 ≤ Fintype.card Q := by
  classical
  let H := cutFeeGraph ends univ
  have hH : H.Connected := cutFee_graph_of_connected hall
  obtain ⟨T, hTH, hT⟩ := hH.exists_isTree_le
  let D := T.edgeFinset
  have hedge (s : D) : ∃ e : A, Sym2.mk (ends e) = s.1 := by
    rcases s with ⟨s, hs⟩
    induction s using Sym2.inductionOn with
    | _ i j =>
        have hijT : T.Adj i j := by
          simpa [D, SimpleGraph.mem_edgeFinset] using hs
        have hijH := hTH hijT
        obtain ⟨e, _, he | he⟩ := (cutFeeGraph_adj hijH.ne).1 hijH
        · exact ⟨e, by simp [he]⟩
        · exact ⟨e, by simp [he, Sym2.eq_swap]⟩
  let pick (s : D) : A := Classical.choose (hedge s)
  have hpick (s : D) : Sym2.mk (ends (pick s)) = s.1 :=
    Classical.choose_spec (hedge s)
  let K : Finset A := univ.image pick
  have hKcard : K.card ≤ D.card := by
    simpa [K] using (card_image_le : (univ.image pick).card ≤ univ.card)
  have hKconn : Connected ends K := by
    apply cutFee_connected_of_graph
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, inferInstance⟩
    intro i j
    obtain ⟨p⟩ := hT.isConnected i j
    refine ⟨?_⟩
    induction p with
    | nil => exact .nil
    | @cons a b d hab p ih =>
        have hs : s(a, b) ∈ T.edgeFinset := by
          simpa [SimpleGraph.mem_edgeFinset] using hab
        let s' : D := ⟨s(a, b), hs⟩
        have he := Sym2.mk_eq_mk_iff.mp (hpick s')
        have hmem : pick s' ∈ K := mem_image.mpr ⟨s', mem_univ _, rfl⟩
        exact .cons ((cutFeeGraph_adj hab.ne).2 ⟨pick s', hmem, he⟩) ih
  refine ⟨K, hKconn, ?_⟩
  exact (Nat.add_le_add_right hKcard 1).trans (by simpa [D] using hT.card_edgeFinset.le)

omit [Fintype I] [Nonempty I] [Fintype E] [DecidableEq E] in
private theorem cutFee_eq_of_reachable {ends : E → I × I} {Z : Finset E}
    {f : I → Bool} (hf : ∀ e ∈ Z, f (ends e).1 = f (ends e).2) {i j : I}
    (hij : (cutFeeGraph ends Z).Reachable i j) : f i = f j := by
  obtain ⟨p⟩ := hij
  induction p with
  | nil => rfl
  | @cons a b d hab p ih =>
      obtain ⟨e, he, h | h⟩ := (cutFeeGraph_adj hab.ne).1 hab
      · have hh : f a = f b := by simpa [h] using hf e he
        exact hh.trans ih
      · have hh : f b = f a := by simpa [h] using hf e he
        exact hh.symm.trans ih

omit [Fintype E] in
private theorem cutFee_small_completion {ends : E → I × I} (Z F : Finset E)
    (hconn : Connected ends (Z ∪ F)) :
    ∃ K : Finset E, K ⊆ F \ Z ∧ Connected ends (Z ∪ K) ∧
      K.card + 1 ≤ Nat.card (cutFeeGraph ends Z).ConnectedComponent := by
  classical
  let G := cutFeeGraph ends Z
  let Q := G.ConnectedComponent
  let comp : I → Q := G.connectedComponentMk
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Nonempty Q := ⟨comp (Classical.choice (inferInstance : Nonempty I))⟩
  let A := {e : E // e ∈ F \ Z}
  let endsQ : A → Q × Q := fun e ↦ (comp (ends e.1).1, comp (ends e.1).2)
  have hZcomp (e : E) (he : e ∈ Z) : comp (ends e).1 = comp (ends e).2 := by
    by_cases hloop : (ends e).1 = (ends e).2
    · exact congrArg comp hloop
    apply SimpleGraph.ConnectedComponent.sound
    exact ((cutFeeGraph_adj hloop).2 ⟨e, he, Or.inl rfl⟩).reachable
  have hAQ : Connected endsQ univ := by
    intro g hg q r
    let f : I → Bool := fun i ↦ g (comp i)
    have hf (e : E) (he : e ∈ Z ∪ F) : f (ends e).1 = f (ends e).2 := by
      rcases mem_union.mp he with heZ | heF
      · exact congrArg g (hZcomp e heZ)
      · by_cases heZ : e ∈ Z
        · exact congrArg g (hZcomp e heZ)
        · exact hg ⟨e, mem_sdiff.mpr ⟨heF, heZ⟩⟩ (mem_univ _)
    have hall : ∀ i j, f i = f j := hconn f hf
    induction q using SimpleGraph.ConnectedComponent.ind with
    | _ i =>
      induction r using SimpleGraph.ConnectedComponent.ind with
      | _ j => exact hall i j
  obtain ⟨KQ, hKQconn, hKQcard⟩ := cutFee_small_connected endsQ hAQ
  let K : Finset E := KQ.image fun e ↦ e.1
  have hKsub : K ⊆ F \ Z := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    exact a.2
  have hrep_exists (q : Q) : ∃ i : I, comp i = q := by
    induction q using SimpleGraph.ConnectedComponent.ind with
    | _ i => exact ⟨i, rfl⟩
  let rep (q : Q) : I := Classical.choose (hrep_exists q)
  have hrep (q : Q) : comp (rep q) = q := Classical.choose_spec (hrep_exists q)
  have hKconn : Connected ends (Z ∪ K) := by
    intro f hf i j
    have hfZ (e : E) (he : e ∈ Z) : f (ends e).1 = f (ends e).2 :=
      hf e (mem_union_left _ he)
    let g : Q → Bool := fun q ↦ f (rep q)
    have hg (a : A) (ha : a ∈ KQ) : g (endsQ a).1 = g (endsQ a).2 := by
      have haK : a.1 ∈ K := mem_image.mpr ⟨a, ha, rfl⟩
      have heq := hf a.1 (mem_union_right _ haK)
      have hl : f (rep (comp (ends a.1).1)) = f (ends a.1).1 := by
        apply cutFee_eq_of_reachable hfZ
        apply SimpleGraph.ConnectedComponent.exact
        exact (hrep _).trans rfl
      have hr : f (rep (comp (ends a.1).2)) = f (ends a.1).2 := by
        apply cutFee_eq_of_reachable hfZ
        apply SimpleGraph.ConnectedComponent.exact
        exact (hrep _).trans rfl
      exact hl.trans (heq.trans hr.symm)
    have hgall : ∀ q r, g q = g r := hKQconn g hg
    have hi : f i = g (comp i) := by
      symm
      apply cutFee_eq_of_reachable hfZ
      apply SimpleGraph.ConnectedComponent.exact
      exact hrep _
    have hj : f j = g (comp j) := by
      symm
      apply cutFee_eq_of_reachable hfZ
      apply SimpleGraph.ConnectedComponent.exact
      exact hrep _
    exact hi.trans ((hgall _ _).trans hj.symm)
  refine ⟨K, hKsub, hKconn, ?_⟩
  exact (Nat.add_le_add_right card_image_le 1).trans (by
    simpa [Q] using hKQcard)

omit [Nonempty I] in
private theorem cutFee_component_bound (ends : E → I × I) (S Z : Finset E)
    (hSZ : S ⊆ Z) (k : ℕ)
    (hcut : ∀ g : I → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ S, g (ends e).1 = g (ends e).2) →
      k ≤ (univ.filter fun e ↦ g (ends e).1 ≠ g (ends e).2).card) :
    k * (Nat.card (cutFeeGraph ends Z).ConnectedComponent - 1) ≤
      2 * (univ \ Z).card := by
  classical
  let G := cutFeeGraph ends Z
  let Q := G.ConnectedComponent
  let comp : I → Q := G.connectedComponentMk
  letI : Fintype Q := Fintype.ofFinite Q
  by_cases hq : Fintype.card Q ≤ 1
  · rw [Nat.card_eq_fintype_card]
    change k * (Fintype.card Q - 1) ≤ 2 * (univ \ Z).card
    simp [Nat.sub_eq_zero_of_le hq]
  have hq2 : 2 ≤ Fintype.card Q := by omega
  letI : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  have hrep_exists (q : Q) : ∃ i : I, comp i = q := by
    induction q using SimpleGraph.ConnectedComponent.ind with
    | _ i => exact ⟨i, rfl⟩
  let rep (q : Q) : I := Classical.choose (hrep_exists q)
  have hrep (q : Q) : comp (rep q) = q := Classical.choose_spec (hrep_exists q)
  let color (q : Q) : I → Bool := fun i ↦ decide (comp i = q)
  have hnonconstant (q : Q) : ∃ i j, color q i ≠ color q j := by
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card Q)
    let r := if a = q then b else a
    have hr : r ≠ q := by
      by_cases haq : a = q
      · dsimp [r]
        rw [if_pos haq]
        subst a
        exact Ne.symm hab
      · simp [r, haq]
    refine ⟨rep q, rep r, ?_⟩
    simp [color, hrep, hr]
  have hZeq (e : E) (he : e ∈ Z) : comp (ends e).1 = comp (ends e).2 := by
    by_cases hloop : (ends e).1 = (ends e).2
    · exact congrArg comp hloop
    apply SimpleGraph.ConnectedComponent.sound
    exact ((cutFeeGraph_adj hloop).2 ⟨e, he, Or.inl rfl⟩).reachable
  have hcuts (q : Q) :
      k ≤ (univ.filter fun e ↦
        color q (ends e).1 ≠ color q (ends e).2).card := by
    apply hcut (color q) (hnonconstant q)
    intro e he
    have := hZeq e (hSZ he)
    simp only [color]
    rw [this]
  have hinner (e : E) :
      (∑ q : Q, if color q (ends e).1 ≠ color q (ends e).2 then 1 else 0) ≤
        if e ∈ univ \ Z then 2 else 0 := by
    by_cases heZ : e ∈ Z
    · have hc := hZeq e heZ
      simp [color, hc, heZ]
    · have heP : e ∈ univ \ Z := mem_sdiff.mpr ⟨mem_univ _, heZ⟩
      by_cases hc : comp (ends e).1 = comp (ends e).2
      · simp [color, hc, heP]
      · have heach (q : Q) :
            (if color q (ends e).1 ≠ color q (ends e).2 then 1 else 0) =
              (if q = comp (ends e).1 then 1 else 0) +
                if q = comp (ends e).2 then 1 else 0 := by
            by_cases h₁ : q = comp (ends e).1
            · by_cases h₂ : q = comp (ends e).2
              · exact (hc (h₁.symm.trans h₂)).elim
              · have h₁' := h₁.symm
                have h₂' : comp (ends e).2 ≠ q := fun h ↦ h₂ h.symm
                have hc₁ : color q (ends e).1 = true := by simp [color, h₁']
                have hc₂ : color q (ends e).2 = false := by simp [color, h₂']
                rw [hc₁, hc₂, if_pos h₁, if_neg h₂]
                decide
            · by_cases h₂ : q = comp (ends e).2
              · have h₁' : comp (ends e).1 ≠ q := fun h ↦ h₁ h.symm
                have h₂' := h₂.symm
                have hc₁ : color q (ends e).1 = false := by simp [color, h₁']
                have hc₂ : color q (ends e).2 = true := by simp [color, h₂']
                rw [hc₁, hc₂, if_neg h₁, if_pos h₂]
                decide
              · have h₁' : comp (ends e).1 ≠ q := fun h ↦ h₁ h.symm
                have h₂' : comp (ends e).2 ≠ q := fun h ↦ h₂ h.symm
                have hc₁ : color q (ends e).1 = false := by simp [color, h₁']
                have hc₂ : color q (ends e).2 = false := by simp [color, h₂']
                rw [hc₁, hc₂, if_neg h₁, if_neg h₂]
                decide
        rw [sum_congr rfl (fun q _ ↦ heach q), sum_add_distrib]
        simp [heP]
  have hsum :
      (∑ q : Q, (univ.filter fun e ↦
        color q (ends e).1 ≠ color q (ends e).2).card) ≤
        2 * (univ \ Z).card := by
    calc
      (∑ q : Q, (univ.filter fun e ↦
          color q (ends e).1 ≠ color q (ends e).2).card) =
          ∑ q : Q, ∑ e : E,
            if color q (ends e).1 ≠ color q (ends e).2 then 1 else 0 := by
              apply sum_congr rfl
              intro q _
              rw [card_filter]
      _ = ∑ e : E, ∑ q : Q,
            if color q (ends e).1 ≠ color q (ends e).2 then 1 else 0 := sum_comm
      _ ≤ ∑ e : E, if e ∈ univ \ Z then 2 else 0 :=
          sum_le_sum fun e _ ↦ hinner e
      _ = 2 * (univ \ Z).card := by
          rw [← sum_filter]
          have heq : (univ.filter fun e : E ↦ e ∈ univ \ Z) = univ \ Z := by ext; simp
          rw [heq]
          simp [mul_comm]
  have hlower : k * Fintype.card Q ≤
      ∑ q : Q, (univ.filter fun e ↦
        color q (ends e).1 ≠ color q (ends e).2).card := by
    calc
      k * Fintype.card Q = ∑ _q : Q, k := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun q _ ↦ hcuts q
  rw [Nat.card_eq_fintype_card]
  exact (Nat.mul_le_mul_left k (Nat.sub_le _ _)).trans (hlower.trans hsum)

private theorem cutFee_exists_completion (ends : E → I × I) (S : Finset E)
    (k : ℕ) (hk : 0 < k) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hzero : ∀ e ∈ S, w e = 0)
    (hcut : ∀ g : I → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ S, g (ends e).1 = g (ends e).2) →
      k ≤ (univ.filter fun e ↦ g (ends e).1 ≠ g (ends e).2).card) :
    ∃ F : Finset E, Connected ends (S ∪ F) ∧
      (k : ℝ) * (∑ e ∈ F, w e) ≤ 2 * ∑ e, w e := by
  classical
  induction hn : (univ.filter fun e ↦ 0 < w e).card using Nat.strong_induction_on
      generalizing w with
  | h n ih =>
      let P := univ.filter fun e ↦ 0 < w e
      let Z := univ.filter fun e ↦ w e = 0
      have hSZ : S ⊆ Z := by intro e he; simp [Z, hzero e he]
      have hPcard : P.card = n := hn
      by_cases hP : P = ∅
      · have hwall (e : E) : w e = 0 := by
          have he : e ∉ P := by simp [hP]
          simp only [P, mem_filter, mem_univ, true_and, not_lt] at he
          exact le_antisymm he (hw e)
        refine ⟨univ \ S, ?_, by simp [hwall]⟩
        have heq : S ∪ (univ \ S) = univ := by ext; simp
        rw [heq]
        intro g hg i j
        by_cases hij : g i = g j
        · exact hij
        · have hc := hcut g ⟨i, j, hij⟩ (fun e _ ↦ hg e (mem_univ e))
          have hempty : (univ.filter fun e ↦
              g (ends e).1 ≠ g (ends e).2) = ∅ := by
            ext e
            simp [hg e (mem_univ e)]
          simp [hempty] at hc
          omega
      · have hPne : P.Nonempty := nonempty_iff_ne_empty.mpr hP
        let a := P.inf' hPne w
        obtain ⟨e₀, he₀P, he₀⟩ := exists_mem_eq_inf' hPne w
        have ha : a = w e₀ := he₀
        have ha0 : 0 < a := by rw [ha]; exact (mem_filter.mp he₀P).2
        have hale (e : E) (he : e ∈ P) : a ≤ w e := inf'_le w he
        let w' : E → ℝ := fun e ↦ if 0 < w e then w e - a else 0
        have hw' (e : E) : 0 ≤ w' e := by
          dsimp [w']
          split
          · exact sub_nonneg.mpr (hale e (by simp_all [P]))
          · rfl
        have hzero' : ∀ e ∈ S, w' e = 0 := by
          intro e he
          simp [w', hzero e he]
        let P' := univ.filter fun e ↦ 0 < w' e
        have hP'sub : P' ⊆ P := by
          intro e he
          have he' := (mem_filter.mp he).2
          simp only [w'] at he'
          split at he'
          · simp_all [P]
          · simp at he'
        have he₀not : e₀ ∉ P' := by simp [P', w', (mem_filter.mp he₀P).2, ← ha]
        have hP'lt : P'.card < n := by
          rw [← hPcard]
          exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hP'sub, fun heq ↦ he₀not (heq ▸ he₀P)⟩)
        obtain ⟨F, hFconn, hFcost⟩ := ih P'.card hP'lt w' hw' hzero' rfl
        obtain ⟨K, hKsub, hKconn, hKcard⟩ := cutFee_small_completion Z F (by
          exact connected_mono hFconn (by
            intro e he
            rcases mem_union.mp he with he | he
            · exact mem_union_left _ (hSZ he)
            · exact mem_union_right _ he))
        have hZzero (e : E) (he : e ∈ Z) : w e = 0 := (mem_filter.mp he).2
        have hZP : univ \ Z = P := by
          ext e
          simp only [mem_sdiff, mem_univ, true_and, P, Z, mem_filter]
          exact ⟨fun he ↦ lt_of_le_of_ne (hw e) (Ne.symm he),
            fun he hzero ↦ (ne_of_gt he) hzero⟩
        have hKFP : K ⊆ F := hKsub.trans sdiff_subset
        have hKP : K ⊆ P := by
          intro e he
          rw [← hZP]
          exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (hKsub he)).2⟩
        have hKcost' : (∑ e ∈ K, w' e) ≤ ∑ e ∈ F, w' e :=
          sum_le_sum_of_subset_of_nonneg hKFP (fun e _ _ ↦ hw' e)
        have hwrel (e : E) (he : e ∈ P) : w e = w' e + a := by
          simp [w', (mem_filter.mp he).2]
        have htotal : (∑ e, w e) = (∑ e, w' e) + a * P.card := by
          calc
            (∑ e, w e) = ∑ e, (w' e + if e ∈ P then a else 0) := by
              apply sum_congr rfl
              intro e _
              by_cases he : e ∈ P
              · simp [he, hwrel e he]
              · have hnpos : ¬ 0 < w e := by simpa [P] using he
                have hz : w e = 0 := le_antisymm (not_lt.mp hnpos) (hw e)
                simp [he, w', hz]
            _ = (∑ e, w' e) + a * P.card := by
              rw [sum_add_distrib]
              simp [mul_comm]
        have hKcost : (∑ e ∈ K, w e) = (∑ e ∈ K, w' e) + a * K.card := by
          calc
            (∑ e ∈ K, w e) = ∑ e ∈ K, (w' e + a) := by
              apply sum_congr rfl
              intro e he
              exact hwrel e (hKP he)
            _ = _ := by simp [sum_add_distrib, mul_comm]
        have hcard := cutFee_component_bound ends S Z hSZ k hcut
        have hKbound : k * K.card ≤ 2 * P.card := by
          rw [hZP] at hcard
          have hkle : K.card ≤ Nat.card (cutFeeGraph ends Z).ConnectedComponent - 1 := by
            omega
          exact (Nat.mul_le_mul_left k hkle).trans hcard
        have hKboundR : (k : ℝ) * K.card ≤ 2 * P.card := by exact_mod_cast hKbound
        let R := Z \ S
        refine ⟨R ∪ K, ?_, ?_⟩
        · have heq : S ∪ (R ∪ K) = Z ∪ K := by
            ext e
            simp [R]
            tauto
          rwa [heq]
        · have hdisj : Disjoint R K := by
            apply disjoint_left.mpr
            intro e heR heK
            exact (mem_sdiff.mp (hKsub heK)).2 (mem_sdiff.mp heR).1
          rw [sum_union hdisj, sum_eq_zero (fun e he ↦ hZzero e (mem_sdiff.mp he).1),
            zero_add, hKcost, htotal]
          nlinarith [hFcost, hKcost']

/-- A cut lower bound controls the weighted connection fee of a free edge set. -/
theorem cut_fee (ends : E → I × I) (w : E → ℝ) (S : Finset E) (k : ℕ)
    (hk : 0 < k) (hw : ∀ e, 0 ≤ w e)
    (hcut : ∀ g : I → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ S, g (ends e).1 = g (ends e).2) →
      k ≤ (univ.filter fun e ↦ g (ends e).1 ≠ g (ends e).2).card) :
    (k : ℝ) * fee ends w S ≤ 2 * ∑ e ∈ Sᶜ, w e := by
  classical
  let w₀ : E → ℝ := fun e ↦ if e ∈ S then 0 else w e
  have hw₀ (e : E) : 0 ≤ w₀ e := by
    by_cases he : e ∈ S <;> simp [w₀, he, hw e]
  have hz₀ : ∀ e ∈ S, w₀ e = 0 := by
    intro e he
    simp [w₀, he]
  obtain ⟨F, hFconn, hFcost⟩ :=
    cutFee_exists_completion ends S k hk w₀ hw₀ hz₀ hcut
  have hconn : Connected ends (S ∪ (F \ S)) := by
    have heq : S ∪ (F \ S) = S ∪ F := by
      ext e
      simp
    rwa [heq]
  have hall : Connected ends univ := connected_mono hFconn (subset_univ _)
  have hfee := fee_le (ends := ends) (w := w) hall hconn
  have hFsum : (∑ e ∈ F, w₀ e) = ∑ e ∈ F \ S, w e := by
    calc
      (∑ e ∈ F, w₀ e) = ∑ e ∈ F \ S, w₀ e := by
        rw [← sum_subset (s₁ := F \ S) (s₂ := F) sdiff_subset]
        intro e heF heNot
        have heS : e ∈ S := by
          by_contra heS
          exact heNot (mem_sdiff.mpr ⟨heF, heS⟩)
        simp [w₀, heS]
      _ = ∑ e ∈ F \ S, w e := by
        apply sum_congr rfl
        intro e he
        simp [w₀, (mem_sdiff.mp he).2]
  have htotal : (∑ e, w₀ e) = ∑ e ∈ Sᶜ, w e := by
    calc
      (∑ e, w₀ e) = ∑ e ∈ Sᶜ, w₀ e := by
        rw [← sum_subset (s₁ := Sᶜ) (s₂ := univ) (subset_univ _)]
        intro e _ heNot
        have heS : e ∈ S := by simpa using heNot
        simp [w₀, heS]
      _ = ∑ e ∈ Sᶜ, w e := by
        apply sum_congr rfl
        intro e he
        simp [w₀, (mem_compl.mp he)]
  rw [hFsum, htotal] at hFcost
  nlinarith

#print axioms RailBridge.cut_fee

end

end RailBridge
