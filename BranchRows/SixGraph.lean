import BranchRows.Base

namespace RailBridge.Branch

open Finset Paired
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {a : B × Hub ≃ E × Bool}

def baseSix (a : B × Hub ≃ E × Bool) (e : E) : B × B :=
  ((a.symm (e, false)).1, (a.symm (e, true)).1)

def graphSix (a : B × Hub ≃ E × Bool) :
    (B × Cell) ⊕ E → (B × Hub) × (B × Hub)
  | .inl (b, j) => ((b, (corners j).1), (b, (corners j).2))
  | .inr e => (a.symm (e, false), a.symm (e, true))

def portsSix (a : B × Hub ≃ E × Bool) (b : B) (v : Hub) :
    Fin 4 → (B × Cell) ⊕ E :=
  Fin.cases (.inr (a (b, v)).1) (fun j => .inl (b, cellAt v j))

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem baseSix_loopless (hd : ∀ b : B,
    Function.Injective (fun v : Hub => (a (b, v)).1)) :
    ∀ e, (baseSix a e).1 ≠ (baseSix a e).2 := by
  intro e h
  let u := a.symm (e, false)
  let v := a.symm (e, true)
  have huv : u.1 = v.1 := h
  have hedge : (a (u.1, u.2)).1 = (a (v.1, v.2)).1 := by
    simp [u, v]
  have hport : u.2 = v.2 := hd u.1 (by simpa [huv] using hedge)
  have : u = v := Prod.ext huv hport
  have := congrArg a this
  simp [u, v] at this

omit [Fintype B] in
theorem baseSix_star (hd : ∀ b : B,
    Function.Injective (fun v : Hub => (a (b, v)).1)) (b : B) :
    univ.image (fun v : Hub => (a (b, v)).1) = Paired.star (baseSix a) b := by
  ext e
  simp only [mem_image, mem_univ, true_and, Paired.star, mem_filter]
  constructor
  · rintro ⟨v, rfl⟩
    cases hh : (a (b, v)).2
    · have hfirst : (baseSix a (a (b, v)).1).1 = b := by
        change (a.symm ((a (b, v)).1, false)).1 = b
        rw [← show a (b, v) = ((a (b, v)).1, false) from Prod.ext rfl hh,
          a.symm_apply_apply]
      have hne := baseSix_loopless hd (a (b, v)).1
      have hother : (baseSix a (a (b, v)).1).2 ≠ b :=
        fun h => hne (hfirst.trans h.symm)
      simp [hfirst, hother]
    · have hsecond : (baseSix a (a (b, v)).1).2 = b := by
        change (a.symm ((a (b, v)).1, true)).1 = b
        rw [← show a (b, v) = ((a (b, v)).1, true) from Prod.ext rfl hh,
          a.symm_apply_apply]
      have hne := baseSix_loopless hd (a (b, v)).1
      have hother : (baseSix a (a (b, v)).1).1 ≠ b :=
        fun h => hne (h.trans hsecond.symm)
      simp [hsecond, hother]
  · intro h
    by_cases h0 : (baseSix a e).1 = b
    · refine ⟨(a.symm (e, false)).2, ?_⟩
      have hp : (b, (a.symm (e, false)).2) = a.symm (e, false) :=
        Prod.ext h0.symm rfl
      rw [hp, a.apply_symm_apply]
    · have h1 : (baseSix a e).2 = b := by
        by_cases h1 : (baseSix a e).2 = b <;> simp_all
      refine ⟨(a.symm (e, true)).2, ?_⟩
      have hp : (b, (a.symm (e, true)).2) = a.symm (e, true) :=
        Prod.ext h1.symm rfl
      rw [hp, a.apply_symm_apply]

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem portsSix_injective (a : B × Hub ≃ E × Bool) (b : B) (v : Hub) :
    Function.Injective (portsSix a b v) := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · intro j
    refine Fin.cases (fun _ => rfl) (fun _ h => ?_) j
    change Sum.inr (a (b, v)).1 = Sum.inl _ at h
    exact Sum.noConfusion h
  · intro j
    refine Fin.cases (fun h => ?_) (fun k h => ?_) j
    · change Sum.inl _ = Sum.inr (a (b, v)).1 at h
      exact Sum.noConfusion h
    · change Sum.inl (b, cellAt v i) = Sum.inl (b, cellAt v k) at h
      exact congrArg Fin.succ
        (cellAt_injective v (Prod.mk.inj (Sum.inl.inj h)).2)

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem graphSix_loopless (hd : ∀ b : B,
    Function.Injective (fun v : Hub => (a (b, v)).1)) :
    ∀ e, (graphSix a e).1 ≠ (graphSix a e).2 := by
  rintro (⟨b, j⟩ | e)
  · simp [graphSix, corners]
  · intro h
    apply baseSix_loopless hd e
    exact congrArg Prod.fst h

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
private theorem graphSix_port_endpoint (a : B × Hub ≃ E × Bool)
    (b : B) (v : Hub) (i : Fin 4) :
    (graphSix a (portsSix a b v i)).1 = (b, v) ∨
      (graphSix a (portsSix a b v i)).2 = (b, v) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · cases hh : (a (b, v)).2
    · apply Or.inl
      change a.symm ((a (b, v)).1, false) = (b, v)
      rw [← show a (b, v) = ((a (b, v)).1, false) from Prod.ext rfl hh,
        a.symm_apply_apply]
    · apply Or.inr
      change a.symm ((a (b, v)).1, true) = (b, v)
      rw [← show a (b, v) = ((a (b, v)).1, true) from Prod.ext rfl hh,
        a.symm_apply_apply]
  · rcases v with ⟨c, k⟩
    cases c
    · exact .inl (by simp [portsSix, graphSix, corners, cellAt])
    · exact .inr (by simp [portsSix, graphSix, corners, cellAt])

theorem portsSix_star (hd : ∀ b : B,
    Function.Injective (fun v : Hub => (a (b, v)).1)) (b : B) (v : Hub) :
    univ.image (portsSix a b v) = Paired.star (graphSix a) (b, v) := by
  ext q
  simp only [mem_image, mem_univ, true_and, Paired.star, mem_filter]
  constructor
  · rintro ⟨i, rfl⟩
    have hi := graphSix_port_endpoint a b v i
    have hn := graphSix_loopless hd (portsSix a b v i)
    rcases hi with hi | hi
    · have hne : (graphSix a (portsSix a b v i)).2 ≠ (b, v) :=
        fun h => hn (hi.trans h.symm)
      simp [hi, hne]
    · have hne : (graphSix a (portsSix a b v i)).1 ≠ (b, v) :=
        fun h => hn (h.trans hi.symm)
      simp [hi, hne]
  · intro hq
    change decide ((graphSix a q).1 = (b, v)) ≠
      decide ((graphSix a q).2 = (b, v)) at hq
    have hend : (graphSix a q).1 = (b, v) ∨ (graphSix a q).2 = (b, v) := by
      by_cases h1 : (graphSix a q).1 = (b, v) <;>
        by_cases h2 : (graphSix a q).2 = (b, v) <;> simp_all
    rcases q with ⟨c, j⟩ | e
    · rcases hend with h | h
      · have hb : c = b := congrArg Prod.fst h
        have hv : (false, j.1) = v := congrArg Prod.snd h
        subst c
        refine ⟨Fin.succ j.2, ?_⟩
        simp [portsSix, graphSix, cellAt, ← hv]
      · have hb : c = b := congrArg Prod.fst h
        have hv : (true, j.2) = v := congrArg Prod.snd h
        subst c
        refine ⟨Fin.succ j.1, ?_⟩
        simp [portsSix, graphSix, cellAt, ← hv]
    · refine ⟨0, ?_⟩
      simp only [portsSix]
      apply congrArg Sum.inr
      rcases hend with h | h
      · have hh := congrArg a h
        simpa [graphSix] using congrArg Prod.fst hh.symm
      · have hh := congrArg a h
        simpa [graphSix] using congrArg Prod.fst hh.symm

private theorem graphSix_degree (hd : ∀ b : B,
    Function.Injective (fun v : Hub => (a (b, v)).1)) :
    ∀ x, (Paired.star (graphSix a) x).card = 4 := by
  rintro ⟨b, v⟩
  rw [← portsSix_star hd b v,
    card_image_of_injective _ (portsSix_injective a b v)]
  simp

private def blockCutSix (f : B × Hub → Bool) (b : B) : ℕ :=
  ∑ j : Cell, jump (f (b, (corners j).1)) (f (b, (corners j).2))

private def linkCutSix (a : B × Hub ≃ E × Bool) (f : B × Hub → Bool) : ℕ :=
  ∑ e : E, jump (f (a.symm (e, false))) (f (a.symm (e, true)))

omit [DecidableEq B] [DecidableEq E] in
private theorem graphSix_boundary (a : B × Hub ≃ E × Bool)
    (f : B × Hub → Bool) :
    boundary (graphSix a) f = (∑ b, blockCutSix f b) + linkCutSix a f := by
  simp only [boundary, Fintype.sum_sum_type, Fintype.sum_prod_type, graphSix,
    blockCutSix, linkCutSix]

private def hubValuesSix (a₀ a₁ a₂ b₀ b₁ b₂ : Bool) : Hub → Bool
  | (false, i) => ![a₀, a₁, a₂] i
  | (true, i) => ![b₀, b₁, b₂] i

private theorem hubValuesSix_eq (f : Hub → Bool) :
    f = hubValuesSix (f (false, 0)) (f (false, 1)) (f (false, 2))
      (f (true, 0)) (f (true, 1)) (f (true, 2)) := by
  funext v
  rcases v with ⟨c, i⟩
  cases c <;> fin_cases i <;> rfl

private theorem blockCutSix_three_values (a₀ a₁ a₂ b₀ b₁ b₂ : Bool)
    (hf : PathSubtour.Nonconstant (hubValuesSix a₀ a₁ a₂ b₀ b₁ b₂)) :
    3 ≤ ∑ j : Cell, jump (hubValuesSix a₀ a₁ a₂ b₀ b₁ b₂ (corners j).1)
      (hubValuesSix a₀ a₁ a₂ b₀ b₁ b₂ (corners j).2) := by
  revert a₀ a₁ a₂ b₀ b₁ b₂
  simp only [PathSubtour.Nonconstant]
  decide +kernel

private theorem blockCutSix_three (f : Hub → Bool)
    (hf : PathSubtour.Nonconstant f) :
    3 ≤ ∑ j : Cell, jump (f (corners j).1) (f (corners j).2) := by
  rw [hubValuesSix_eq f] at hf ⊢
  exact blockCutSix_three_values _ _ _ _ _ _ hf

private theorem blockCutSix_ports_values (a₀ a₁ a₂ b₀ b₁ b₂ c : Bool)
    (hf : 2 ≤ (univ.filter fun v =>
      hubValuesSix a₀ a₁ a₂ b₀ b₁ b₂ v ≠ c).card) :
    6 ≤ (∑ j : Cell, jump (hubValuesSix a₀ a₁ a₂ b₀ b₁ b₂ (corners j).1)
      (hubValuesSix a₀ a₁ a₂ b₀ b₁ b₂ (corners j).2)) +
      ∑ v : Hub, jump (hubValuesSix a₀ a₁ a₂ b₀ b₁ b₂ v) c := by
  revert a₀ a₁ a₂ b₀ b₁ b₂ c
  decide +kernel

private theorem blockCutSix_ports (f : Hub → Bool) (c : Bool)
    (hf : 2 ≤ (univ.filter fun v => f v ≠ c).card) :
    6 ≤ (∑ j : Cell, jump (f (corners j).1) (f (corners j).2)) +
      ∑ v : Hub, jump (f v) c := by
  rw [hubValuesSix_eq f] at hf ⊢
  exact blockCutSix_ports_values _ _ _ _ _ _ c hf

private noncomputable def splitBlocksSix (f : B × Hub → Bool) : Finset B := by
  classical
  exact univ.filter fun b => PathSubtour.Nonconstant fun v => f (b, v)

omit [DecidableEq B] in
private theorem two_splitSix_bound (f : B × Hub → Bool)
    (hs : 2 ≤ (splitBlocksSix f).card) :
    6 ≤ ∑ b, blockCutSix f b := by
  calc
    6 ≤ ∑ b ∈ splitBlocksSix f, 3 := by simp; omega
    _ ≤ ∑ b ∈ splitBlocksSix f, blockCutSix f b := by
      classical
      apply sum_le_sum
      intro b hb
      have hnon : PathSubtour.Nonconstant (fun v => f (b, v)) := by
        simpa [splitBlocksSix] using hb
      simpa [blockCutSix] using blockCutSix_three (fun v => f (b, v)) hnon
    _ ≤ ∑ b, blockCutSix f b :=
      sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

omit [DecidableEq B] in
private theorem uniform_of_not_splitSix (f : B × Hub → Bool) {b : B}
    (hb : b ∉ splitBlocksSix f) (u v : Hub) : f (b, u) = f (b, v) := by
  classical
  by_contra h
  apply hb
  simp only [splitBlocksSix, mem_filter, mem_univ, true_and]
  exact ⟨u, v, h⟩

omit [DecidableEq B] [DecidableEq E] in
private theorem no_splitSix_bound (a : B × Hub ≃ E × Bool)
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (f : B × Hub → Bool) (hf : PathSubtour.Nonconstant f)
    (hs : splitBlocksSix f = ∅) : 6 ≤ linkCutSix a f := by
  let c : B → Bool := fun b => f (b, (false, 0))
  have hu (b : B) (v : Hub) : f (b, v) = c b := by
    apply uniform_of_not_splitSix f
    rw [hs]
    exact not_mem_empty b
  have hcnon : PathSubtour.Nonconstant c := by
    obtain ⟨⟨b, u⟩, ⟨d, v⟩, hne⟩ := hf
    refine ⟨b, d, ?_⟩
    intro heq
    exact hne ((hu b u).trans (heq.trans (hu d v).symm))
  have hbase := hc c hcnon
  have hlink : linkCutSix a f = boundary (baseSix a) c := by
    unfold linkCutSix boundary
    apply sum_congr rfl
    intro e _
    have h0 : f (a.symm (e, false)) = c (baseSix a e).1 := by
      simpa [baseSix] using hu (a.symm (e, false)).1 (a.symm (e, false)).2
    have h1 : f (a.symm (e, true)) = c (baseSix a e).2 := by
      simpa [baseSix] using hu (a.symm (e, true)).1 (a.symm (e, true)).2
    rw [h0, h1]
  rw [hlink]
  exact hbase

private def outsideEdgesSix (a : B × Hub ≃ E × Bool) (c : B → Bool)
    (K : B) : Finset E :=
  univ.filter fun e => (baseSix a e).1 ≠ K ∧ (baseSix a e).2 ≠ K ∧
    c (baseSix a e).1 ≠ c (baseSix a e).2

omit [Fintype B] in
private theorem outside_edgesSix_three (a : B × Hub ≃ E × Bool)
    (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (c : B → Bool) (K u v : B) (hu : u ≠ K) (hv : v ≠ K)
    (huv : c u ≠ c v) : 3 ≤ (outsideEdgesSix a c K).card := by
  let c₀ : B → Bool := fun b => if b = K then false else c b
  let c₁ : B → Bool := fun b => if b = K then true else c b
  have hn₀ : PathSubtour.Nonconstant c₀ := ⟨u, v, by simp [c₀, hu, hv, huv]⟩
  have hn₁ : PathSubtour.Nonconstant c₁ := ⟨u, v, by simp [c₁, hu, hv, huv]⟩
  have h₀ := hc c₀ hn₀
  have h₁ := hc c₁ hn₁
  have h₀' : 6 ≤ (univ.filter fun e =>
      c₀ (baseSix a e).1 ≠ c₀ (baseSix a e).2).card := by
    simpa only [boundary, card_filter, ne_eq, jump, ite_not] using h₀
  have h₁' : 6 ≤ (univ.filter fun e =>
      c₁ (baseSix a e).1 ≠ c₁ (baseSix a e).2).card := by
    simpa only [boundary, card_filter, ne_eq, jump, ite_not] using h₁
  have hstar : (Paired.star (baseSix a) K).card = 6 := by
    rw [← baseSix_star hd K, card_image_of_injective _ (hd K)]
    simp
  have hsum :
      (univ.filter fun e => c₀ (baseSix a e).1 ≠ c₀ (baseSix a e).2).card +
        (univ.filter fun e => c₁ (baseSix a e).1 ≠ c₁ (baseSix a e).2).card =
      2 * (outsideEdgesSix a c K).card +
        (Paired.star (baseSix a) K).card := by
    simp only [card_filter, outsideEdgesSix, Paired.star, sum_add_distrib, mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have hloop := baseSix_loopless hd e
    by_cases he₀ : (baseSix a e).1 = K <;>
      by_cases he₁ : (baseSix a e).2 = K <;>
      cases h₀c : c (baseSix a e).1 <;>
      cases h₁c : c (baseSix a e).2 <;>
      simp_all [c₀, c₁]
  rw [hstar] at hsum
  omega

omit [Fintype B] [DecidableEq E] in
private theorem outside_linkSix_bound (a : B × Hub ≃ E × Bool)
    (f : B × Hub → Bool) (c : B → Bool) (K : B)
    (hu : ∀ b, b ≠ K → ∀ v, f (b, v) = c b) :
    (outsideEdgesSix a c K).card ≤ linkCutSix a f := by
  calc
    (outsideEdgesSix a c K).card =
        ∑ e ∈ outsideEdgesSix a c K, 1 := by simp
    _ = ∑ e ∈ outsideEdgesSix a c K,
        jump (f (a.symm (e, false))) (f (a.symm (e, true))) := by
      apply sum_congr rfl
      intro e he
      have he' := (mem_filter.mp he).2
      have h0 : f (a.symm (e, false)) = c (baseSix a e).1 := by
        simpa [baseSix] using hu (a.symm (e, false)).1
          (by simpa [baseSix] using he'.1) (a.symm (e, false)).2
      have h1 : f (a.symm (e, true)) = c (baseSix a e).2 := by
        simpa [baseSix] using hu (a.symm (e, true)).1
          (by simpa [baseSix] using he'.2.1) (a.symm (e, true)).2
      rw [h0, h1, jump, if_neg he'.2.2]
    _ ≤ ∑ e, jump (f (a.symm (e, false))) (f (a.symm (e, true))) :=
      sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = linkCutSix a f := rfl

omit [Fintype B] [DecidableEq B] in
private theorem port_linkSix_bound (a : B × Hub ≃ E × Bool)
    (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (f : B × Hub → Bool) (K : B) (c : Bool)
    (hu : ∀ b, b ≠ K → ∀ v, f (b, v) = c) :
    (∑ v : Hub, jump (f (K, v)) c) ≤ linkCutSix a f := by
  let w : E → ℕ := fun e => jump (f (a.symm (e, false))) (f (a.symm (e, true)))
  have hw (v : Hub) : w (a (K, v)).1 = jump (f (K, v)) c := by
    cases hh : (a (K, v)).2
    · have hself : a.symm ((a (K, v)).1, false) = (K, v) := by
        rw [← show a (K, v) = ((a (K, v)).1, false) from Prod.ext rfl hh,
          a.symm_apply_apply]
      have hother : (a.symm ((a (K, v)).1, true)).1 ≠ K := by
        intro h
        apply baseSix_loopless hd (a (K, v)).1
        simp [baseSix, hself, h]
      have hout := hu _ hother (a.symm ((a (K, v)).1, true)).2
      simp [w, hself, hout]
    · have hself : a.symm ((a (K, v)).1, true) = (K, v) := by
        rw [← show a (K, v) = ((a (K, v)).1, true) from Prod.ext rfl hh,
          a.symm_apply_apply]
      have hother : (a.symm ((a (K, v)).1, false)).1 ≠ K := by
        intro h
        apply baseSix_loopless hd (a (K, v)).1
        simp [baseSix, hself, h]
      have hout := hu _ hother (a.symm ((a (K, v)).1, false)).2
      simp only [w]
      rw [hself, hout]
      cases f (K, v) <;> cases c <;> rfl
  calc
    (∑ v : Hub, jump (f (K, v)) c) = ∑ v : Hub, w (a (K, v)).1 := by
      apply sum_congr rfl
      intro v _
      exact (hw v).symm
    _ = ∑ e ∈ univ.image (fun v : Hub => (a (K, v)).1), w e := by
      rw [sum_image (hd K).injOn]
    _ ≤ ∑ e, w e := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = linkCutSix a f := rfl

private theorem one_splitSix_bound (a : B × Hub ≃ E × Bool)
    (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (f : B × Hub → Bool) (K : B) (hs : splitBlocksSix f = {K})
    (htrue : 2 ≤ (univ.filter fun x => f x = true).card)
    (hfalse : 2 ≤ (univ.filter fun x => f x = false).card) :
    6 ≤ (∑ b, blockCutSix f b) + linkCutSix a f := by
  let c : B → Bool := fun b => f (b, (false, 0))
  have hu (b : B) (hb : b ≠ K) (v : Hub) : f (b, v) = c b := by
    apply uniform_of_not_splitSix f
    rw [hs]
    simpa
  have hKsplit : PathSubtour.Nonconstant (fun v => f (K, v)) := by
    have : K ∈ splitBlocksSix f := by simp [hs]
    simpa [splitBlocksSix] using this
  have hKthree : 3 ≤ blockCutSix f K := by
    simpa [blockCutSix] using blockCutSix_three (fun v => f (K, v)) hKsplit
  have hsumK : blockCutSix f K ≤ ∑ b, blockCutSix f b :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ K)
  by_cases hdiff : ∃ u, u ≠ K ∧ ∃ v, v ≠ K ∧ c u ≠ c v
  · obtain ⟨u, huK, v, hvK, huv⟩ := hdiff
    have hedge := outside_edgesSix_three a hd hc c K u v huK hvK huv
    have hlink := outside_linkSix_bound a f c K hu
    omega
  · push_neg at hdiff
    let e : E := (a (K, (false, 0))).1
    obtain ⟨u, huK⟩ : ∃ u : B, u ≠ K := by
      cases hh : (a (K, (false, 0))).2
      · have hfirst : (baseSix a e).1 = K := by
          change (a.symm (e, false)).1 = K
          rw [← show a (K, (false, 0)) = (e, false) from Prod.ext rfl hh,
            a.symm_apply_apply]
        refine ⟨(baseSix a e).2, fun h => ?_⟩
        exact baseSix_loopless hd e (hfirst.trans h.symm)
      · have hsecond : (baseSix a e).2 = K := by
          change (a.symm (e, true)).1 = K
          rw [← show a (K, (false, 0)) = (e, true) from Prod.ext rfl hh,
            a.symm_apply_apply]
        refine ⟨(baseSix a e).1, fun h => ?_⟩
        exact baseSix_loopless hd e (h.trans hsecond.symm)
    let out := c u
    have hout (b : B) (hb : b ≠ K) (v : Hub) : f (b, v) = out :=
      (hu b hb v).trans (hdiff b hb u huK)
    have hglobal : 2 ≤ (univ.filter fun x => f x ≠ out).card := by
      cases ho : out
      · simpa [ho] using htrue
      · simpa [ho] using hfalse
    let L : Finset Hub := univ.filter fun v => f (K, v) ≠ out
    have heqL : (univ.filter fun x => f x ≠ out) =
        L.image (fun v => (K, v)) := by
      ext x
      rcases x with ⟨b, v⟩
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hne
        have hb : b = K := by
          by_contra hb
          exact hne (hout b hb v)
        subst b
        exact ⟨v, by simpa [L] using hne, rfl⟩
      · rintro ⟨w, hw, h⟩
        have hw' : f (K, w) ≠ out := by simpa [L] using hw
        cases h
        exact hw'
    have hL : 2 ≤ L.card := by
      rw [heqL, card_image_of_injective _ (Prod.mk_right_injective K)] at hglobal
      exact hglobal
    have hlocal := blockCutSix_ports (fun v => f (K, v)) out
      (by simpa [L] using hL)
    have hports := port_linkSix_bound a hd f K out hout
    change 6 ≤ blockCutSix f K + ∑ v : Hub, jump (f (K, v)) out at hlocal
    omega

theorem graphSix_six
    (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) :
    SixCuts (graphSix a) := by
  intro T hT hTc
  let f : B × Hub → Bool := fun x => decide (x ∈ T)
  have hf : PathSubtour.Nonconstant f := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < Tᶜ.card by omega)
    exact ⟨x, y, by simp [f, hx, mem_compl.mp hy]⟩
  have htrue : 2 ≤ (univ.filter fun x => f x = true).card := by
    have heq : (univ.filter fun x => f x = true) = T := by ext; simp [f]
    rw [heq]
    exact hT
  have hfalse : 2 ≤ (univ.filter fun x => f x = false).card := by
    have heq : (univ.filter fun x => f x = false) = Tᶜ := by ext; simp [f]
    rw [heq]
    exact hTc
  rw [graphSix_boundary a f]
  by_cases hs₂ : 2 ≤ (splitBlocksSix f).card
  · have hblocks := two_splitSix_bound f hs₂
    omega
  have hsle : (splitBlocksSix f).card ≤ 1 := by omega
  by_cases hs0 : splitBlocksSix f = ∅
  · have hlinks := no_splitSix_bound a hc f hf hs0
    omega
  have hspos : 0 < (splitBlocksSix f).card := card_pos.mpr (by
    simpa [nonempty_iff_ne_empty] using hs0)
  have hscard : (splitBlocksSix f).card = 1 := by omega
  obtain ⟨K, hsK⟩ := card_eq_one.mp hscard
  exact one_splitSix_bound a hd hc f K hsK htrue hfalse

private theorem graphSix_small
    (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (f : B × Hub → Bool) (hn : PathSubtour.Nonconstant f)
    (hs : (univ.filter fun x => f x = true).card ≤ 1) :
    4 ≤ boundary (graphSix a) f := by
  have ht : (univ.filter fun x => f x = true).Nonempty := by
    obtain ⟨u, v, h⟩ := hn
    cases hu : f u
    · exact ⟨v, mem_filter.mpr ⟨mem_univ _, by cases hv : f v <;> simp_all⟩⟩
    · exact ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  obtain ⟨w, hw⟩ := card_eq_one.mp (hs.antisymm (card_pos.mpr ht))
  have heq : f = fun x => decide (x = w) := by
    ext x
    have hx : f x = true ↔ x = w := by simpa using Finset.ext_iff.mp hw x
    cases h : f x <;> simp [← hx, h]
  rw [heq, ← graphSix_degree hd w, Paired.star, card_filter, boundary]
  simp [jump, ite_not]

theorem graphSix_quartic
    (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) :
    Quartic (graphSix a) := by
  refine ⟨graphSix_degree hd, ?_⟩
  intro f hf
  let T := univ.filter fun x => f x = true
  by_cases hT : 2 ≤ T.card
  · by_cases hTc : 2 ≤ Tᶜ.card
    · have h6 := graphSix_six hd hc T hT hTc
      have heq : (fun x => decide (x ∈ T)) = f := by
        funext x
        cases h : f x <;> simp [T, h]
      rw [heq] at h6
      omega
    · have hnot : PathSubtour.Nonconstant (fun x => !f x) := by
        obtain ⟨u, v, huv⟩ := hf
        exact ⟨u, v, by simpa using huv⟩
      have hs : (univ.filter fun x => (!f x) = true).card ≤ 1 := by
        have heq : (univ.filter fun x => (!f x) = true) = Tᶜ := by
          ext x
          cases h : f x <;> simp [T, h]
        rw [heq]
        omega
      have hsmall := graphSix_small hd (fun x => !f x) hnot hs
      simpa [boundary, jump] using hsmall
  · have hs : (univ.filter fun x => f x = true).card ≤ 1 := by
      change T.card ≤ 1
      omega
    exact graphSix_small hd f hf hs

#print axioms graphSix_six
#print axioms graphSix_quartic
#print axioms graphSix_loopless

end

end RailBridge.Branch
