import BranchRows.Blocks

/-!
# Cuts of a network of complete bipartite blocks

Two split blocks give six edges. If only one block splits, consider
the labels outside it. Two different labels give at least two other cables.
A single label reduces the cut to one calculation in the split block.
-/

namespace RailBridge.Branch

open Finset Paired
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
private theorem cellAt_injective (v : Hub) : Function.Injective (cellAt v) := by
  rcases v with ⟨c, k⟩
  intro i j h
  cases c
  · simpa [cellAt] using congrArg Prod.snd h
  · simpa [cellAt] using congrArg Prod.fst h

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem portsAt_injective (d : B × Fin 3 ≃ E × Bool) (t : B → Bool)
    (z : E → Bool) (b : B) (v : Hub) : Function.Injective (portsAt d t z b v) := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · intro j
    refine Fin.cases (fun _ => rfl)
      (fun _ h => ?_) j
    change Sum.inr (linkAt d t z b v) = Sum.inl _ at h
    exact Sum.noConfusion h
  · intro j
    refine Fin.cases (fun h => ?_) (fun k h => ?_) j
    · change Sum.inl _ = Sum.inr (linkAt d t z b v) at h
      exact Sum.noConfusion h
    · change Sum.inl (b, cellAt v i) = Sum.inl (b, cellAt v k) at h
      exact congrArg Fin.succ (cellAt_injective v (Prod.mk.inj (Sum.inl.inj h)).2)

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem blocks_loopless (hd : Distinct d) (t : B → Bool) (z : E → Bool) :
    ∀ e, (blocks d t z e).1 ≠ (blocks d t z e).2 := by
  rintro (⟨b, a⟩ | ⟨e, j⟩)
  · simp [blocks, corners]
  · intro h
    apply cable_ne hd e
    simpa [blocks, tipAt, cable] using congrArg (fun x => x.1) h

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
private theorem port_endpoint (d : B × Fin 3 ≃ E × Bool) (t : B → Bool)
    (z : E → Bool) (b : B) (v : Hub) (i : Fin 4) :
    (blocks d t z (portsAt d t z b v i)).1 = (b, v) ∨
      (blocks d t z (portsAt d t z b v i)).2 = (b, v) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := tipAt_link d t z b v
    cases hc : (d (b, (sockets (t b) v).1)).2
    · exact .inl (by simpa [portsAt, blocks, hc] using h)
    · exact .inr (by simpa [portsAt, blocks, hc] using h)
  · rcases v with ⟨c, k⟩
    cases c
    · exact .inl (by simp [portsAt, blocks, corners, cellAt])
    · exact .inr (by simp [portsAt, blocks, corners, cellAt])

theorem portsAt_star (hd : Distinct d) (t : B → Bool) (z : E → Bool)
    (b : B) (v : Hub) :
    univ.image (portsAt d t z b v) = Paired.star (blocks d t z) (b, v) := by
  ext q
  simp only [mem_image, mem_univ, true_and, Paired.star, mem_filter]
  constructor
  · rintro ⟨i, rfl⟩
    have hi := port_endpoint d t z b v i
    have hn := blocks_loopless hd t z (portsAt d t z b v i)
    rcases hi with hi | hi
    · have hne : (blocks d t z (portsAt d t z b v i)).2 ≠ (b, v) :=
        fun h => hn (hi.trans h.symm)
      simp [hi, hne]
    · have hne : (blocks d t z (portsAt d t z b v i)).1 ≠ (b, v) :=
        fun h => hn (h.trans hi.symm)
      simp [hi, hne]
  · intro hq
    change decide ((blocks d t z q).1 = (b, v)) ≠
      decide ((blocks d t z q).2 = (b, v)) at hq
    have hend : (blocks d t z q).1 = (b, v) ∨
        (blocks d t z q).2 = (b, v) := by
      by_cases h1 : (blocks d t z q).1 = (b, v) <;>
        by_cases h2 : (blocks d t z q).2 = (b, v) <;> simp_all
    rcases q with ⟨c, a⟩ | ⟨e, j⟩
    · rcases hend with h | h
      · have hb : c = b := congrArg Prod.fst h
        have hv : (false, a.1) = v := congrArg Prod.snd h
        subst c
        refine ⟨Fin.succ a.2, ?_⟩
        simp [portsAt, blocks, cellAt, ← hv]
      · have hb : c = b := congrArg Prod.fst h
        have hv : (true, a.2) = v := congrArg Prod.snd h
        subst c
        refine ⟨Fin.succ a.1, ?_⟩
        simp [portsAt, blocks, cellAt, ← hv]
    · refine ⟨0, ?_⟩
      simp only [portsAt]
      apply congrArg Sum.inr
      rcases hend with h | h
      · have hh := congrArg (fun x => linkAt d t z x.1 x.2) h
        simpa [blocks, linkAt_tip] using hh.symm
      · have hh := congrArg (fun x => linkAt d t z x.1 x.2) h
        simpa [blocks, linkAt_tip] using hh.symm

theorem blocks_degree (hd : Distinct d) (t : B → Bool) (z : E → Bool) :
    ∀ x, (Paired.star (blocks d t z) x).card = 4 := by
  rintro ⟨b, v⟩
  rw [← portsAt_star hd t z b v,
    card_image_of_injective _ (portsAt_injective d t z b v)]
  simp

private def blockCut (f : B × Hub → Bool) (b : B) : ℕ :=
  ∑ a : Cell, jump (f (b, (corners a).1)) (f (b, (corners a).2))

private def linkCut (d : B × Fin 3 ≃ E × Bool) (t : B → Bool)
    (z : E → Bool) (f : B × Hub → Bool) : ℕ :=
  ∑ e : E, ∑ j : Bool,
    jump (f (tipAt d t z e false j)) (f (tipAt d t z e true j))

omit [DecidableEq B] [DecidableEq E] in
private theorem blocks_boundary (d : B × Fin 3 ≃ E × Bool) (t : B → Bool)
    (z : E → Bool) (f : B × Hub → Bool) :
    boundary (blocks d t z) f = (∑ b, blockCut f b) + linkCut d t z f := by
  simp only [boundary, Fintype.sum_sum_type, Fintype.sum_prod_type, blocks,
    blockCut, linkCut]

private def hubValues (a₀ a₁ a₂ b₀ b₁ b₂ : Bool) : Hub → Bool
  | (false, i) => ![a₀, a₁, a₂] i
  | (true, i) => ![b₀, b₁, b₂] i

private theorem hubValues_eq (f : Hub → Bool) :
    f = hubValues (f (false, 0)) (f (false, 1)) (f (false, 2))
      (f (true, 0)) (f (true, 1)) (f (true, 2)) := by
  funext v
  rcases v with ⟨c, i⟩
  cases c <;> fin_cases i <;> rfl

private theorem blockCut_three_values (a₀ a₁ a₂ b₀ b₁ b₂ : Bool)
    (hf : PathSubtour.Nonconstant (hubValues a₀ a₁ a₂ b₀ b₁ b₂)) :
    3 ≤ ∑ a : Cell, jump (hubValues a₀ a₁ a₂ b₀ b₁ b₂ (corners a).1)
      (hubValues a₀ a₁ a₂ b₀ b₁ b₂ (corners a).2) := by
  revert a₀ a₁ a₂ b₀ b₁ b₂
  simp only [PathSubtour.Nonconstant]
  decide +kernel

private theorem blockCut_three (f : Hub → Bool)
    (hf : PathSubtour.Nonconstant f) :
    3 ≤ ∑ a : Cell, jump (f (corners a).1) (f (corners a).2) := by
  rw [hubValues_eq f] at hf ⊢
  exact blockCut_three_values _ _ _ _ _ _ hf

private theorem blockCut_ports_six_values (a₀ a₁ a₂ b₀ b₁ b₂ c : Bool)
    (hf : 2 ≤ (univ.filter fun v =>
      hubValues a₀ a₁ a₂ b₀ b₁ b₂ v ≠ c).card) :
    6 ≤ (∑ a : Cell, jump (hubValues a₀ a₁ a₂ b₀ b₁ b₂ (corners a).1)
      (hubValues a₀ a₁ a₂ b₀ b₁ b₂ (corners a).2)) +
      ∑ v : Hub, jump (hubValues a₀ a₁ a₂ b₀ b₁ b₂ v) c := by
  revert a₀ a₁ a₂ b₀ b₁ b₂ c
  decide +kernel

private theorem blockCut_ports_six (f : Hub → Bool) (c : Bool)
    (hf : 2 ≤ (univ.filter fun v => f v ≠ c).card) :
    6 ≤ (∑ a : Cell, jump (f (corners a).1) (f (corners a).2)) +
      ∑ v : Hub, jump (f v) c := by
  rw [hubValues_eq f] at hf ⊢
  exact blockCut_ports_six_values _ _ _ _ _ _ c hf

private noncomputable def splitBlocks (f : B × Hub → Bool) : Finset B := by
  classical
  exact univ.filter fun b => PathSubtour.Nonconstant fun v => f (b, v)

omit [DecidableEq B] in
private theorem two_split_bound (f : B × Hub → Bool)
    (hs : 2 ≤ (splitBlocks f).card) :
    6 ≤ ∑ b, blockCut f b := by
  calc
    6 ≤ ∑ b ∈ splitBlocks f, 3 := by simp; omega
    _ ≤ ∑ b ∈ splitBlocks f, blockCut f b := by
      classical
      apply sum_le_sum
      intro b hb
      have hnon : PathSubtour.Nonconstant (fun v => f (b, v)) := by
        simpa [splitBlocks] using hb
      simpa [blockCut] using blockCut_three (fun v => f (b, v)) hnon
    _ ≤ ∑ b, blockCut f b :=
      sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

omit [DecidableEq B] in
private theorem uniform_of_not_split (f : B × Hub → Bool) {b : B}
    (hb : b ∉ splitBlocks f) (u v : Hub) : f (b, u) = f (b, v) := by
  classical
  by_contra h
  apply hb
  simp only [splitBlocks, mem_filter, mem_univ, true_and]
  exact ⟨u, v, h⟩

omit [DecidableEq B] [DecidableEq E] in
private theorem no_split_bound (d : B × Fin 3 ≃ E × Bool) (hc : ThreeCuts d)
    (t : B → Bool) (z : E → Bool) (f : B × Hub → Bool)
    (hf : PathSubtour.Nonconstant f) (hs : splitBlocks f = ∅) :
    6 ≤ linkCut d t z f := by
  let c : B → Bool := fun b => f (b, (false, 0))
  have hu (b : B) (v : Hub) : f (b, v) = c b := by
    apply uniform_of_not_split f
    · rw [hs]
      exact not_mem_empty b
  have hcnon : PathSubtour.Nonconstant c := by
    obtain ⟨⟨b, u⟩, ⟨a, v⟩, hne⟩ := hf
    refine ⟨b, a, ?_⟩
    intro heq
    apply hne
    exact (hu b u).trans (heq.trans (hu a v).symm)
  have hbase : 3 ≤ boundary (cable d) c := by
    simpa only [boundary, card_filter, ne_eq, jump, ite_not] using hc c hcnon
  have hlink : linkCut d t z f = 2 * boundary (cable d) c := by
    unfold linkCut boundary
    rw [two_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [Fintype.sum_bool]
    have h0 (j : Bool) : f (tipAt d t z e false j) = c (cable d e).1 := by
      simpa [tipAt, cable] using hu (tipAt d t z e false j).1
        (tipAt d t z e false j).2
    have h1 (j : Bool) : f (tipAt d t z e true j) = c (cable d e).2 := by
      simpa [tipAt, cable] using hu (tipAt d t z e true j).1
        (tipAt d t z e true j).2
    rw [h0 false, h1 false, h0 true, h1 true]
  rw [hlink]
  omega

private def outsideEdges (d : B × Fin 3 ≃ E × Bool) (c : B → Bool)
    (K : B) : Finset E :=
  univ.filter fun e => (cable d e).1 ≠ K ∧ (cable d e).2 ≠ K ∧
    c (cable d e).1 ≠ c (cable d e).2

omit [Fintype B] in
private theorem outside_edges_two (d : B × Fin 3 ≃ E × Bool)
    (hd : Distinct d) (hc : ThreeCuts d)
    (c : B → Bool) (K u v : B) (hu : u ≠ K) (hv : v ≠ K)
    (huv : c u ≠ c v) : 2 ≤ (outsideEdges d c K).card := by
  let c₀ : B → Bool := fun b => if b = K then false else c b
  let c₁ : B → Bool := fun b => if b = K then true else c b
  have hn₀ : PathSubtour.Nonconstant c₀ := ⟨u, v, by simp [c₀, hu, hv, huv]⟩
  have hn₁ : PathSubtour.Nonconstant c₁ := ⟨u, v, by simp [c₁, hu, hv, huv]⟩
  have h₀ := hc c₀ hn₀
  have h₁ := hc c₁ hn₁
  have hstar : (Paired.star (cable d) K).card = 3 := by
    rw [cable_star hd K, card_image_of_injective _ (hd K)]
    simp
  have hsum :
      (univ.filter fun e => c₀ (cable d e).1 ≠ c₀ (cable d e).2).card +
        (univ.filter fun e => c₁ (cable d e).1 ≠ c₁ (cable d e).2).card =
      2 * (outsideEdges d c K).card + (Paired.star (cable d) K).card := by
    simp only [card_filter, outsideEdges, Paired.star, sum_add_distrib, mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have hloop := cable_ne hd e
    by_cases he₀ : (cable d e).1 = K <;>
      by_cases he₁ : (cable d e).2 = K <;>
      cases h₀c : c (cable d e).1 <;>
      cases h₁c : c (cable d e).2 <;>
      simp_all [c₀, c₁]
  rw [hstar] at hsum
  omega

omit [Fintype B] [DecidableEq E] in
private theorem outside_link_bound (d : B × Fin 3 ≃ E × Bool)
    (t : B → Bool) (z : E → Bool) (f : B × Hub → Bool)
    (c : B → Bool) (K : B)
    (hu : ∀ b, b ≠ K → ∀ v, f (b, v) = c b) :
    2 * (outsideEdges d c K).card ≤ linkCut d t z f := by
  calc
    2 * (outsideEdges d c K).card =
        ∑ e ∈ outsideEdges d c K, ∑ _j : Bool, 1 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ outsideEdges d c K, ∑ j : Bool,
        jump (f (tipAt d t z e false j))
          (f (tipAt d t z e true j)) := by
      apply sum_congr rfl
      intro e he
      apply sum_congr rfl
      intro j _
      have he' := (mem_filter.mp he).2
      have h0 : f (tipAt d t z e false j) = c (cable d e).1 := by
        simpa [tipAt, cable] using
          hu (tipAt d t z e false j).1 (by simpa [tipAt, cable] using he'.1)
            (tipAt d t z e false j).2
      have h1 : f (tipAt d t z e true j) = c (cable d e).2 := by
        simpa [tipAt, cable] using
          hu (tipAt d t z e true j).1 (by simpa [tipAt, cable] using he'.2.1)
            (tipAt d t z e true j).2
      rw [h0, h1, jump, if_neg he'.2.2]
    _ ≤ ∑ e, ∑ j : Bool, jump (f (tipAt d t z e false j))
        (f (tipAt d t z e true j)) :=
      sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = linkCut d t z f := rfl

omit [Fintype B] [DecidableEq B] in
private theorem port_link_bound (hd : Distinct d) (t : B → Bool) (z : E → Bool)
    (f : B × Hub → Bool) (K : B) (c : Bool)
    (hu : ∀ b, b ≠ K → ∀ v, f (b, v) = c) :
    (∑ v : Hub, jump (f (K, v)) c) ≤ linkCut d t z f := by
  let w : E × Bool → ℕ := fun q =>
    jump (f (tipAt d t z q.1 false q.2)) (f (tipAt d t z q.1 true q.2))
  have hw (v : Hub) : w (linkAt d t z K v) = jump (f (K, v)) c := by
    have hend := tipAt_link d t z K v
    cases hh : (d (K, (sockets (t K) v).1)).2
    · have hother : (tipAt d t z (linkAt d t z K v).1 true
          (linkAt d t z K v).2).1 ≠ K := by
        have hn := cable_ne hd (linkAt d t z K v).1
        have hbase : (tipAt d t z (linkAt d t z K v).1 false
            (linkAt d t z K v).2).1 = K :=
          congrArg Prod.fst (show tipAt d t z (linkAt d t z K v).1 false
            (linkAt d t z K v).2 = (K, v) by simpa [hh] using hend)
        intro hother
        apply hn
        simpa [tipAt, cable] using hbase.trans hother.symm
      have hout := hu _ hother
        (tipAt d t z (linkAt d t z K v).1 true (linkAt d t z K v).2).2
      simp only [w]
      rw [show tipAt d t z (linkAt d t z K v).1 false
        (linkAt d t z K v).2 = (K, v) by simpa [hh] using hend, hout]
    · have hother : (tipAt d t z (linkAt d t z K v).1 false
          (linkAt d t z K v).2).1 ≠ K := by
        have hn := cable_ne hd (linkAt d t z K v).1
        have hbase : (tipAt d t z (linkAt d t z K v).1 true
            (linkAt d t z K v).2).1 = K :=
          congrArg Prod.fst (show tipAt d t z (linkAt d t z K v).1 true
            (linkAt d t z K v).2 = (K, v) by simpa [hh] using hend)
        intro hother
        apply hn
        simpa [tipAt, cable] using hother.trans hbase.symm
      have hout := hu _ hother
        (tipAt d t z (linkAt d t z K v).1 false (linkAt d t z K v).2).2
      simp only [w]
      rw [show tipAt d t z (linkAt d t z K v).1 true
        (linkAt d t z K v).2 = (K, v) by simpa [hh] using hend, hout]
      cases f (K, v) <;> cases c <;> rfl
  calc
    (∑ v : Hub, jump (f (K, v)) c) =
        ∑ v : Hub, w (linkAt d t z K v) := by
      apply sum_congr rfl
      intro v _
      exact (hw v).symm
    _ = ∑ q ∈ univ.image (linkAt d t z K), w q := by
      rw [sum_image (linkAt_injective hd t z K).injOn]
    _ ≤ ∑ q, w q := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = linkCut d t z f := by
      rw [Fintype.sum_prod_type]
      rfl

private theorem one_split_bound (hd : Distinct d) (hc : ThreeCuts d)
    (t : B → Bool) (z : E → Bool) (f : B × Hub → Bool) (K : B)
    (hs : splitBlocks f = {K})
    (htrue : 2 ≤ (univ.filter fun x => f x = true).card)
    (hfalse : 2 ≤ (univ.filter fun x => f x = false).card) :
    6 ≤ (∑ b, blockCut f b) + linkCut d t z f := by
  let c : B → Bool := fun b => f (b, (false, 0))
  have hu (b : B) (hb : b ≠ K) (v : Hub) : f (b, v) = c b := by
    apply uniform_of_not_split f
    rw [hs]
    simpa
  have hKsplit : PathSubtour.Nonconstant (fun v => f (K, v)) := by
    have : K ∈ splitBlocks f := by simp [hs]
    simpa [splitBlocks] using this
  have hKthree : 3 ≤ blockCut f K := by
    simpa [blockCut] using blockCut_three (fun v => f (K, v)) hKsplit
  have hsumK : blockCut f K ≤ ∑ b, blockCut f b :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ K)
  by_cases hdiff : ∃ u, u ≠ K ∧ ∃ v, v ≠ K ∧ c u ≠ c v
  · obtain ⟨u, huK, v, hvK, huv⟩ := hdiff
    have hedge := outside_edges_two d hd hc c K u v huK hvK huv
    have hlink := outside_link_bound d t z f c K hu
    omega
  · push_neg at hdiff
    let e : E := (d (K, (0 : Fin 3))).1
    have heq : d (K, (0 : Fin 3)) = (e, (d (K, (0 : Fin 3))).2) :=
      Prod.ext rfl rfl
    obtain ⟨u, huK⟩ : ∃ u : B, u ≠ K := by
      cases hh : (d (K, (0 : Fin 3))).2
      · have hfirst : (cable d e).1 = K := by
          change (d.symm (e, false)).1 = K
          rw [← hh, ← heq, d.symm_apply_apply]
        refine ⟨(cable d e).2, fun h => ?_⟩
        exact cable_ne hd e (hfirst.trans h.symm)
      · have hsecond : (cable d e).2 = K := by
          change (d.symm (e, true)).1 = K
          rw [← hh, ← heq, d.symm_apply_apply]
        refine ⟨(cable d e).1, fun h => ?_⟩
        exact cable_ne hd e (h.trans hsecond.symm)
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
    have hlocal := blockCut_ports_six (fun v => f (K, v)) out (by simpa [L] using hL)
    have hports := port_link_bound hd t z f K out hout
    change 6 ≤ blockCut f K + ∑ v : Hub, jump (f (K, v)) out at hlocal
    omega

theorem blocks_six (hd : Distinct d) (hc : ThreeCuts d)
    (t : B → Bool) (z : E → Bool) : SixCuts (blocks d t z) := by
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
  rw [blocks_boundary d t z f]
  by_cases hs₂ : 2 ≤ (splitBlocks f).card
  · have hblocks := two_split_bound f hs₂
    omega
  have hsle : (splitBlocks f).card ≤ 1 := by omega
  by_cases hs0 : splitBlocks f = ∅
  · have hlinks := no_split_bound d hc t z f hf hs0
    omega
  have hspos : 0 < (splitBlocks f).card := card_pos.mpr (by
    simpa [nonempty_iff_ne_empty] using hs0)
  have hscard : (splitBlocks f).card = 1 := by omega
  obtain ⟨K, hsK⟩ := card_eq_one.mp hscard
  exact one_split_bound hd hc t z f K hsK htrue hfalse

private theorem blocks_small (hd : Distinct d) (t : B → Bool) (z : E → Bool)
    (f : B × Hub → Bool) (hn : PathSubtour.Nonconstant f)
    (hs : (univ.filter fun x => f x = true).card ≤ 1) :
    4 ≤ boundary (blocks d t z) f := by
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
  rw [heq, ← blocks_degree hd t z w, Paired.star, card_filter, boundary]
  simp [jump, ite_not]

theorem blocks_quartic (hd : Distinct d) (hc : ThreeCuts d)
    (t : B → Bool) (z : E → Bool) : Quartic (blocks d t z) := by
  refine ⟨blocks_degree hd t z, ?_⟩
  intro f hf
  let T := univ.filter fun x => f x = true
  by_cases hT : 2 ≤ T.card
  · by_cases hTc : 2 ≤ Tᶜ.card
    · have h6 := blocks_six hd hc t z T hT hTc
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
      have hsmall := blocks_small hd t z (fun x => !f x) hnot hs
      simpa [boundary, jump] using hsmall
  · have hs : (univ.filter fun x => f x = true).card ≤ 1 := by
      change T.card ≤ 1
      omega
    exact blocks_small hd t z f hf hs

theorem blocks_simple (hd : Distinct d) (hc : ThreeCuts d)
    (t : B → Bool) (z : E → Bool) :
    ∀ u v, u ≠ v →
      (Paired.star (blocks d t z) u ∩ Paired.star (blocks d t z) v).card ≤ 1 := by
  intro u v h
  have hn : 4 ≤ Fintype.card (B × Hub) := by
    have hp : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨u.1⟩
    simp only [Hub,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  exact (blocks_six hd hc t z).simple (blocks_quartic hd hc t z) hn u v h

#print axioms blocks_six
#print axioms blocks_quartic
#print axioms blocks_simple

end

end RailBridge.Branch
