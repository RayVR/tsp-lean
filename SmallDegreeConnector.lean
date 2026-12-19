import KFiveConnector
import ConnectorTransport
import ShoreCuts
import PinCuts

/-!
# Connector blocks of degree at most four

The strict cut bound prevents two internal edges between the same children.
A block with three or four children must be the complete five-vertex block.
-/

namespace CutParityLaw

open Finset

noncomputable section

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

private def shore (S : Finset I) (i : I) : Bool := decide (i ∈ S)

/-- A bijective pin list counts four incidences at each selected child. -/
theorem pin_incidence_count (hu : Function.Bijective (pinList u e)) (S : Finset I) :
    (∑ j, if (u j).1 ∈ S then 1 else 0) +
      ∑ b, ((if (e b).1.1 ∈ S then 1 else 0) +
        if (e b).2.1 ∈ S then 1 else 0) = 4 * S.card := by
  classical
  have h := pin_total hu (fun p : I × Fin 4 => if p.1 ∈ S then 1 else 0)
  have hleft : (∑ i, ∑ _ : Fin 4, if i ∈ S then 1 else 0) = 4 * S.card := by
    simp [sum_ite, Nat.mul_comm]
  rw [hleft] at h
  have heq :
      (∑ b, ((if (e b).2.1 ∈ S then 1 else 0) +
        if (e b).1.1 ∈ S then 1 else 0)) =
      ∑ b, ((if (e b).1.1 ∈ S then 1 else 0) +
        if (e b).2.1 ∈ S then 1 else 0) := by
    apply sum_congr rfl
    intro b _
    omega
  rw [heq] at h
  omega

/-- A shore boundary plus two times its internal edge count equals its incidence count. -/
theorem outlet_add_internal (hu : Function.Bijective (pinList u e)) (S : Finset I) :
    outlet (lower e) (Prod.fst ∘ u) (shore S) +
      2 * (univ.filter fun b => (e b).1.1 ∈ S ∧ (e b).2.1 ∈ S).card =
      4 * S.card := by
  classical
  rw [← pin_incidence_count hu S]
  unfold outlet crossing shore lower
  simp only [Function.comp_apply, Bool.decide_eq_true, card_filter]
  have he :
      (∑ b, (if decide ((e b).1.1 ∈ S) ≠ decide ((e b).2.1 ∈ S) then 1 else 0)) +
          2 * (univ.filter fun b => (e b).1.1 ∈ S ∧ (e b).2.1 ∈ S).card =
        ∑ b, ((if (e b).1.1 ∈ S then 1 else 0) +
          if (e b).2.1 ∈ S then 1 else 0) := by
    have hc : (univ.filter fun b => (e b).1.1 ∈ S ∧ (e b).2.1 ∈ S).card =
        ∑ b, if (e b).1.1 ∈ S ∧ (e b).2.1 ∈ S then 1 else 0 := by
      simp
    rw [hc, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    by_cases h₁ : (e b).1.1 ∈ S <;> by_cases h₂ : (e b).2.1 ∈ S <;>
      simp [h₁, h₂]
  have hu' : (∑ j, (decide ((u j).1 ∈ S)).toNat) =
      ∑ j, if (u j).1 ∈ S then 1 else 0 := by
    apply sum_congr rfl
    intro j _
    by_cases h : (u j).1 ∈ S <;> simp [h]
  have he' := congrArg (fun n => n + ∑ j, (decide ((u j).1 ∈ S)).toNat) he
  rw [hu'] at he'
  rw [hu']
  simpa [add_assoc, add_comm, add_left_comm] using he'

/-- Strict two-child cuts permit at most one edge on each unordered pair. -/
theorem internal_edge_unique
    (h3 : 3 ≤ Fintype.card I)
    (hu : Function.Bijective (pinList u e))
    (ht : ∀ f : I → Bool, 2 ≤ (univ.filter fun i => f i = true).card →
      (∃ i, f i = false) → 4 < outlet (lower e) (Prod.fst ∘ u) f)
    {b c : B}
    (hbc : ((e b).1.1 = (e c).1.1 ∧ (e b).2.1 = (e c).2.1) ∨
      ((e b).1.1 = (e c).2.1 ∧ (e b).2.1 = (e c).1.1))
    (hne : (e b).1.1 ≠ (e b).2.1) : b = c := by
  classical
  let S : Finset I := {(e b).1.1, (e b).2.1}
  have hScard : S.card = 2 := card_pair hne
  have htrue : 2 ≤ (univ.filter fun i => shore S i = true).card := by
    simp [shore, hScard]
  by_contra hneq
  have hproper : ∃ i, shore S i = false := by
    by_cases hp : ∃ i, shore S i = false
    · exact hp
    push_neg at hp
    have hsub : (univ : Finset I) ⊆ S := by
      intro i _
      simpa [shore] using hp i
    have hcard : Fintype.card I ≤ 2 := by
      rw [← card_univ, ← hScard]
      exact card_le_card hsub
    omega
  have hout := ht (shore S) htrue hproper
  have hid := outlet_add_internal hu S
  rw [hScard] at hid
  have hbmem : b ∈ univ.filter fun d => (e d).1.1 ∈ S ∧ (e d).2.1 ∈ S := by
    simp [S]
  have hcmem : c ∈ univ.filter fun d => (e d).1.1 ∈ S ∧ (e d).2.1 ∈ S := by
    rcases hbc with hbc | hbc <;> simp [S, hbc]
  have htwo : 2 ≤ (univ.filter fun d => (e d).1.1 ∈ S ∧ (e d).2.1 ∈ S).card := by
    have hlt := one_lt_card.mpr ⟨b, hbmem, c, hcmem, hneq⟩
    omega
  omega

/-- An internal edge maps injectively to its unordered pair of children. -/
theorem internal_pair_injective
    (h3 : 3 ≤ Fintype.card I)
    (hu : Function.Bijective (pinList u e))
    (hr : RegularShore (lower e) (Prod.fst ∘ u))
    (ht : ∀ f : I → Bool, 2 ≤ (univ.filter fun i => f i = true).card →
      (∃ i, f i = false) → 4 < outlet (lower e) (Prod.fst ∘ u) f) :
    Function.Injective (fun b : B => ({(e b).1.1, (e b).2.1} : Finset I)) := by
  classical
  intro b c hbc
  change ({(e b).1.1, (e b).2.1} : Finset I) =
    {(e c).1.1, (e c).2.1} at hbc
  have hc₁ : (e c).1.1 = (e b).1.1 ∨ (e c).1.1 = (e b).2.1 := by
    have hm : (e c).1.1 ∈ ({(e b).1.1, (e b).2.1} : Finset I) := by
      rw [hbc]
      simp
    simpa using hm
  have hc₂ : (e c).2.1 = (e b).1.1 ∨ (e c).2.1 = (e b).2.1 := by
    have hm : (e c).2.1 ∈ ({(e b).1.1, (e b).2.1} : Finset I) := by
      rw [hbc]
      simp
    simpa using hm
  apply internal_edge_unique h3 hu ht
  · rcases hc₁ with h₁ | h₁ <;> rcases hc₂ with h₂ | h₂
    · exact (hr.loopless c (h₁.trans h₂.symm)).elim
    · exact Or.inl ⟨h₁.symm, h₂.symm⟩
    · exact Or.inr ⟨h₂.symm, h₁.symm⟩
    · exact (hr.loopless c (h₁.trans h₂.symm)).elim
  · exact hr.loopless b

/-- The number of internal edges is at most the number of child pairs. -/
theorem internal_edge_card_le
    (h3 : 3 ≤ Fintype.card I)
    (hu : Function.Bijective (pinList u e))
    (hr : RegularShore (lower e) (Prod.fst ∘ u))
    (ht : ∀ f : I → Bool, 2 ≤ (univ.filter fun i => f i = true).card →
      (∃ i, f i = false) → 4 < outlet (lower e) (Prod.fst ∘ u) f) :
    Fintype.card B ≤ Nat.choose (Fintype.card I) 2 := by
  classical
  let P := {s : Finset I // s.card = 2}
  let code : B → P := fun b =>
    ⟨{(e b).1.1, (e b).2.1}, card_pair (hr.loopless b)⟩
  have hcode : Function.Injective code := by
    intro b c h
    apply internal_pair_injective h3 hu hr ht
    exact congrArg Subtype.val h
  have hle := Fintype.card_le_of_injective code hcode
  let Q := {s : Finset I // s ∈ (univ : Finset I).powersetCard 2}
  let φ : Equiv P Q :=
    ⟨fun s => ⟨s, by simp [s.property]⟩,
      fun s => ⟨s, (mem_powersetCard.mp s.property).2⟩,
      by intro s; rfl, by intro s; rfl⟩
  rw [Fintype.card_congr φ, Fintype.card_coe, card_powersetCard, card_univ] at hle
  exact hle

/-- Three internal incidences at each child force distinct root incidences. -/
theorem root_map_injective
    (hu : Function.Bijective (pinList u e))
    (hinter : ∀ i, (∑ b, ((if (e b).1.1 = i then 1 else 0) +
      if (e b).2.1 = i then 1 else 0)) = 3) :
    Function.Injective (fun j => (u j).1) := by
  classical
  have hrootCount (i : I) :
      (univ.filter fun j => (u j).1 = i).card = 1 := by
    have hp := pin_incidence_count hu ({i} : Finset I)
    simp only [mem_singleton] at hp
    rw [hinter i, card_singleton] at hp
    have hs : (∑ j, if (u j).1 = i then 1 else 0) = 1 := by omega
    simpa using hs
  intro j k hjk
  have hj : j ∈ univ.filter fun l => (u l).1 = (u j).1 := by simp
  have hk : k ∈ univ.filter fun l => (u l).1 = (u j).1 := by simp [hjk]
  obtain ⟨l, hl⟩ := card_eq_one.mp (hrootCount (u j).1)
  rw [hl] at hj hk
  have hjl : j = l := by simpa using hj
  have hkl : k = l := by simpa using hk
  exact hjl.trans hkl.symm

/-- Each strict regular block with at most four children is a connector block. -/
theorem small_degree_connector {I B : Type} [Fintype I] [Fintype B]
    {u : Fin 4 → I × Fin 4}
    {e : B → (I × Fin 4) × (I × Fin 4)}
    (h3 : 3 ≤ Fintype.card I)
    (h4 : Fintype.card I ≤ 4)
    (hu : Function.Bijective (pinList u e))
    (hr : RegularShore (lower e) (Prod.fst ∘ u))
    (ht : ∀ f : I → Bool, 2 ≤ (univ.filter fun i => f i = true).card →
      (∃ i, f i = false) → 4 < outlet (lower e) (Prod.fst ∘ u) f) :
    Connector u e := by
  classical
  letI : DecidableEq I := Classical.decEq I
  have hpin := Fintype.card_congr (Equiv.ofBijective (pinList u e) hu)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at hpin
  have hedge := internal_edge_card_le h3 hu hr ht
  have hI : Fintype.card I = 4 := by
    have hcases : Fintype.card I = 3 ∨ Fintype.card I = 4 := by omega
    rcases hcases with hI | hI
    · rw [hI, Nat.choose_two_right] at hedge
      norm_num at hedge
      omega
    · exact hI
  have hB : Fintype.card B = 6 := by omega
  let child : Equiv (Fin 4) I := Fintype.equivOfCardEq (by simpa using hI.symm)
  let P := {s : Finset I // s.card = 2}
  let edgePair : B → P := fun b =>
    ⟨{(e b).1.1, (e b).2.1}, card_pair (hr.loopless b)⟩
  have hedgePair : Function.Bijective edgePair := by
    apply (Fintype.bijective_iff_injective_and_card edgePair).2
    refine ⟨?_, ?_⟩
    · intro b c h
      apply internal_pair_injective h3 hu hr ht
      exact congrArg Subtype.val h
    · let Q := {s : Finset I // s ∈ (univ : Finset I).powersetCard 2}
      let φ : Equiv P Q :=
        ⟨fun s => ⟨s, by simp [s.property]⟩,
          fun s => ⟨s, (mem_powersetCard.mp s.property).2⟩,
          by intro s; rfl, by intro s; rfl⟩
      rw [hB, Fintype.card_congr φ, Fintype.card_coe, card_powersetCard,
        card_univ, hI]
      decide
  let edgeEquiv : Equiv B P := Equiv.ofBijective edgePair hedgePair
  have hinter (i : Fin 4) :
      (∑ b, ((if (e b).1.1 = child i then 1 else 0) +
        if (e b).2.1 = child i then 1 else 0)) = 3 := by
    have hsum :
        (∑ b, ((if (e b).1.1 = child i then 1 else 0) +
          if (e b).2.1 = child i then 1 else 0)) =
        ∑ s : P, if child i ∈ s.1 then 1 else 0 := by
      rw [← Equiv.sum_comp edgeEquiv]
      apply sum_congr rfl
      intro b _
      have hs : (edgeEquiv b).1 =
          ({(e b).1.1, (e b).2.1} : Finset I) := rfl
      have hn := hr.loopless b
      by_cases h₁ : (e b).1.1 = child i <;>
        by_cases h₂ : (e b).2.1 = child i <;>
        simp [hs, h₁, h₂, eq_comm]
      exact (hn (h₁.trans h₂.symm)).elim
    rw [hsum]
    let ψ : Equiv P {s : Finset (Fin 4) // s.card = 2} :=
      Equiv.subtypeEquiv child.symm.finsetCongr (by
        intro s
        rw [Equiv.finsetCongr_apply, card_map])
    let P₄ := {s : Finset (Fin 4) // s.card = 2}
    let q₀ : Fin 6 → P₄ := fun p =>
      ⟨{(KFive.pair p).1, (KFive.pair p).2}, card_pair (KFive.distinct p)⟩
    have hq₀ : Function.Bijective q₀ := by decide
    let pairEquiv : Equiv (Fin 6) P₄ := Equiv.ofBijective q₀ hq₀
    calc
      (∑ s : P, if child i ∈ s.1 then 1 else 0) =
          ∑ s : P, if i ∈ (ψ s).1 then 1 else 0 := by
        apply sum_congr rfl
        intro s _
        have hm : child i ∈ s.1 ↔ i ∈ (ψ s).1 := by
          change child i ∈ s.1 ↔
            i ∈ Finset.map child.symm.toEmbedding s.1
          simp
        exact if_congr hm rfl rfl
      _ = ∑ s : {s : Finset (Fin 4) // s.card = 2},
          if i ∈ s.1 then 1 else 0 :=
        Equiv.sum_comp ψ (fun s : P₄ => if i ∈ s.1 then 1 else 0)
      _ = ∑ p : Fin 6, if i ∈ (pairEquiv p).1 then 1 else 0 := by
        symm
        exact Equiv.sum_comp pairEquiv (fun s : P₄ => if i ∈ s.1 then 1 else 0)
      _ = 3 := by
        change (∑ p : Fin 6,
          if i ∈ ({(KFive.pair p).1, (KFive.pair p).2} : Finset (Fin 4))
          then 1 else 0) = 3
        fin_cases i <;> decide
  let root : Fin 4 → I := fun j => (u j).1
  have hrootInj : Function.Injective root := by
    apply root_map_injective hu
    intro z
    obtain ⟨i, rfl⟩ := child.surjective z
    exact hinter i
  have hroot : Function.Bijective root :=
    (Fintype.bijective_iff_injective_and_card root).2
      ⟨hrootInj, by simp [hI]⟩
  let η : Equiv (Fin 4) I := Equiv.ofBijective root hroot
  let pairMap : Fin 6 → P := fun p =>
    ⟨{η (KFive.pair p).1, η (KFive.pair p).2},
      card_pair (η.injective.ne (KFive.distinct p))⟩
  have hpairMap : Function.Bijective pairMap := by
    apply (Fintype.bijective_iff_injective_and_card pairMap).2
    refine ⟨?_, ?_⟩
    · intro p q hpq
      have hs := congrArg Subtype.val hpq
      have hs' := congrArg (Finset.map η.symm.toEmbedding) hs
      have hcanon : Function.Injective
          (fun p : Fin 6 => ({(KFive.pair p).1, (KFive.pair p).2} : Finset (Fin 4))) := by
        decide
      apply hcanon
      simpa [pairMap] using hs'
    · simpa [hB] using Fintype.card_congr edgeEquiv
  let pairEquiv : Equiv (Fin 6) P := Equiv.ofBijective pairMap hpairMap
  let β : Equiv (Fin 6) B := pairEquiv.trans edgeEquiv.symm
  have hβ (p : Fin 6) :
      ({(e (β p)).1.1, (e (β p)).2.1} : Finset I) =
        {η (KFive.pair p).1, η (KFive.pair p).2} := by
    have hp : edgePair (β p) = pairMap p := by
      change edgeEquiv (edgeEquiv.symm (pairEquiv p)) = pairEquiv p
      exact edgeEquiv.apply_symm_apply _
    exact congrArg Subtype.val hp
  have horient (p : Fin 6) :
      ((e (β p)).1.1 = η (KFive.pair p).1 ∧
        (e (β p)).2.1 = η (KFive.pair p).2) ∨
      ((e (β p)).1.1 = η (KFive.pair p).2 ∧
        (e (β p)).2.1 = η (KFive.pair p).1) := by
    have h₁ : (e (β p)).1.1 = η (KFive.pair p).1 ∨
        (e (β p)).1.1 = η (KFive.pair p).2 := by
      have hm : (e (β p)).1.1 ∈
          ({(e (β p)).1.1, (e (β p)).2.1} : Finset I) := by simp
      rw [hβ p] at hm
      simpa using hm
    have h₂ : (e (β p)).2.1 = η (KFive.pair p).1 ∨
        (e (β p)).2.1 = η (KFive.pair p).2 := by
      have hm : (e (β p)).2.1 ∈
          ({(e (β p)).1.1, (e (β p)).2.1} : Finset I) := by simp
      rw [hβ p] at hm
      simpa using hm
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact (hr.loopless (β p) (h₁.trans h₂.symm)).elim
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₁, h₂⟩
    · exact (hr.loopless (β p) (h₁.trans h₂.symm)).elim
  let τ (p : Fin 6) : Equiv.Perm Bool :=
    if (e (β p)).1.1 = η (KFive.pair p).1 then Equiv.refl Bool
    else Equiv.swap false true
  have hτ (p : Fin 6) (s : Bool) :
      (pinList u e (.inr (β p, τ p s))).1 =
        η (pinList (KFive.rootPorts (fun _ => Equiv.refl (Fin 4)))
          (KFive.inner (fun _ => Equiv.refl (Fin 4))) (.inr (p,s))).1 := by
    rcases horient p with hp | hp
    · have ha : (e (β p)).1.1 = η (KFive.pair p).1 := hp.1
      cases s <;> simp [τ, ha, KFive.inner, KFive.pair, pinList, hp]
    · have ha : (e (β p)).1.1 ≠ η (KFive.pair p).1 := by
        intro h
        exact KFive.distinct p (η.injective (h.symm.trans hp.1))
      have hab : η (KFive.pair p).2 ≠ η (KFive.pair p).1 :=
        η.injective.ne (KFive.distinct p).symm
      have hba : (KFive.pair p).2 ≠ (KFive.pair p).1 := (KFive.distinct p).symm
      have hswap : τ p = Equiv.swap false true := by simp [τ, ha]
      rw [hswap]
      cases s <;> simp [KFive.inner, KFive.pair, pinList, hp, hab, hba]
  let edgeDom : Equiv (Fin 6 × Bool) (B × Bool) :=
    ⟨fun z => (β z.1, τ z.1 z.2),
      fun z => (β.symm z.1, (τ (β.symm z.1)).symm z.2),
      by intro z; simp, by intro z; simp⟩
  let domain : Equiv (Fin 4 ⊕ Fin 6 × Bool) (Fin 4 ⊕ B × Bool) :=
    Equiv.sumCongr (Equiv.refl (Fin 4)) edgeDom
  let r₀ : Fin 4 → Equiv.Perm (Fin 4) := fun _ => Equiv.refl (Fin 4)
  let canonical : Equiv (Fin 4 ⊕ Fin 6 × Bool) (Fin 4 × Fin 4) :=
    Equiv.ofBijective (pinList (KFive.rootPorts r₀) (KFive.inner r₀))
      (KFive.pins_once r₀)
  let actual : Equiv (Fin 4 ⊕ B × Bool) (I × Fin 4) :=
    Equiv.ofBijective (pinList u e) hu
  let F : Fin 4 × Fin 4 → I × Fin 4 :=
    fun z => actual (domain (canonical.symm z))
  have hpreserve (z : Fin 4 ⊕ Fin 6 × Bool) :
      (actual (domain z)).1 = η (canonical z).1 := by
    rcases z with j | ⟨p,s⟩
    · change (u j).1 = η j
      rfl
    · exact hτ p s
  have hFfirst (i j : Fin 4) : (F (i,j)).1 = η i := by
    change (actual (domain (canonical.symm (i,j)))).1 = η i
    rw [hpreserve]
    simp
  let ρfun (i j : Fin 4) : Fin 4 := (F (i,j)).2
  have hρfun (i : Fin 4) : Function.Bijective (ρfun i) := by
    apply (Fintype.bijective_iff_injective_and_card (ρfun i)).2
    refine ⟨?_, by rfl⟩
    intro j k hjk
    have hF : F (i,j) = F (i,k) := by
      apply Prod.ext
      · exact (hFfirst i j).trans (hFfirst i k).symm
      · exact hjk
    have ha := actual.injective hF
    have hd := domain.injective ha
    have hc := canonical.symm.injective hd
    exact congrArg Prod.snd hc
  let ρ (i : Fin 4) : Equiv.Perm (Fin 4) := Equiv.ofBijective (ρfun i) (hρfun i)
  have hFfull (i j : Fin 4) : F (i,j) = (η i, ρ i j) := by
    apply Prod.ext
    · exact hFfirst i j
    · rfl
  have hFroot (j : Fin 4) : F (j,j) = u j := by
    change actual (domain (canonical.symm (j,j))) = actual (.inl j)
    have hc : canonical.symm (j,j) = .inl j := by
      rw [canonical.symm_apply_eq]
      rfl
    rw [hc]
    rfl
  have hFedge (p : Fin 6) (s : Bool) :
      F (pinList (KFive.rootPorts r₀) (KFive.inner r₀) (.inr (p,s))) =
        pinList u e (.inr (β p, τ p s)) := by
    change actual (domain (canonical.symm
      (pinList (KFive.rootPorts r₀) (KFive.inner r₀) (.inr (p,s))))) =
      actual (.inr (β p, τ p s))
    have hc : canonical.symm
        (pinList (KFive.rootPorts r₀) (KFive.inner r₀) (.inr (p,s))) =
        .inr (p,s) := by
      rw [canonical.symm_apply_eq]
      rfl
    rw [hc]
    rfl
  apply (KFive.connector ρ).transfer η β
  · intro j
    rw [← hFroot j, hFfull]
    rfl
  · intro p
    dsimp only
    rcases horient p with hp | hp
    · left
      have ha : (e (β p)).1.1 = η (KFive.pair p).1 := hp.1
      have h₀ := hFedge p false
      have h₁ := hFedge p true
      simpa [r₀, KFive.inner, KFive.rootPorts, pinList, τ, ha, hFfull] using
        (congrArg₂ Prod.mk h₀ h₁).symm
    · right
      have ha : (e (β p)).1.1 ≠ η (KFive.pair p).1 := by
        intro h
        exact KFive.distinct p (η.injective (h.symm.trans hp.1))
      have h₀ := hFedge p false
      have h₁ := hFedge p true
      simpa [r₀, KFive.inner, KFive.rootPorts, pinList, τ, ha, hFfull] using
        (congrArg₂ Prod.mk h₁ h₀).symm

#print axioms pin_incidence_count
#print axioms outlet_add_internal
#print axioms internal_edge_unique
#print axioms internal_pair_injective
#print axioms internal_edge_card_le
#print axioms root_map_injective
#print axioms small_degree_connector

end
end CutParityLaw
