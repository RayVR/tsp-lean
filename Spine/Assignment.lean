import RegularMatching
import PrefixAssignment

/-!
# Assignments along a spine

Balanced directed edges decompose into ordered matchings. A second assignment
uses the other port at each arrival.
-/

namespace Spine

open Finset

noncomputable section

variable {I E : Type} [Fintype I] [LinearOrder I] [BoundedOrder I]
  [Nontrivial I] [Fintype E] [DecidableEq E]

private def sourceSlot (p : I × Bool) : I :=
  if p.1 = ⊥ then if p.2 then ⊤ else ⊥ else p.1

private def targetSlot (p : I × Bool) : I :=
  if p.1 = ⊤ then if p.2 then ⊤ else ⊥ else p.1

omit [Fintype I] [Nontrivial I] in
private lemma sourceSlot_src (p : I × Bool) (hp : p.1 ≠ ⊤) :
    TightChain.src (sourceSlot p) = p.1 := by
  rcases p with ⟨i, t⟩
  by_cases hbot : i = ⊥
  · subst hbot
    cases t <;> simp [sourceSlot, TightChain.src, bot_ne_top]
  · simp [sourceSlot, TightChain.src, hbot, hp]

omit [Fintype I] [Nontrivial I] in
private lemma targetSlot_dst (p : I × Bool) (hp : p.1 ≠ ⊥) :
    TightChain.dst (targetSlot p) = p.1 := by
  rcases p with ⟨i, t⟩
  by_cases htop : i = ⊤
  · subst htop
    cases t <;> simp [targetSlot, TightChain.dst, bot_ne_top]
  · simp [targetSlot, TightChain.dst, hp, htop]

omit [Fintype I] in
private lemma sourceSlot_tip (p : I × Bool) (hp : p.1 = ⊥) :
    p.2 = decide (sourceSlot p = ⊤) := by
  rcases p with ⟨i, t⟩
  simp only at hp
  subst i
  cases t <;> simp [sourceSlot, bot_ne_top]

omit [Fintype I] in
private lemma targetSlot_tip (p : I × Bool) (hp : p.1 = ⊤) :
    p.2 = decide (targetSlot p = ⊤) := by
  rcases p with ⟨i, t⟩
  simp only at hp
  subst i
  cases t <;> simp [targetSlot, bot_ne_top]

omit [Fintype I] [BoundedOrder I] [Nontrivial I] [DecidableEq E] in
private lemma pair_card_le_first (f : E → I × Bool) (i : I) (t : Bool) :
    (univ.filter fun e => f e = (i, t)).card ≤
      (univ.filter fun e => (f e).1 = i).card := by
  apply card_le_card
  intro e he
  have h := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst h⟩

omit [Fintype I] [DecidableEq E] in
private lemma source_fibers (q : ℕ) (a b : E → I × Bool)
    (ha : ∀ i, (univ.filter fun e => (a e).1 = i).card =
      if i = ⊥ then 2 * q else if i = ⊤ then 0 else q)
    (hb : ∀ i, (univ.filter fun e => (b e).1 = i).card =
      if i = ⊥ then 0 else if i = ⊤ then 2 * q else q)
    (hp : ∀ p : I × Bool,
      (univ.filter fun e => a e = p).card + (univ.filter fun e => b e = p).card = q)
    (halt : ∀ e, (a e).1 < (b e).1) (j : I) :
    (univ.filter fun e => sourceSlot (a e) = j).card = q := by
  have ha_top (e : E) : (a e).1 ≠ ⊤ := ne_top_of_lt (halt e)
  have hb_bot : (univ.filter fun e => (b e).1 = (⊥ : I)).card = 0 := by
    simpa using hb ⊥
  by_cases hjbot : j = ⊥
  · subst hjbot
    have hbpair : (univ.filter fun e => b e = ((⊥, false) : I × Bool)).card = 0 := by
      have hle := pair_card_le_first b ⊥ false
      omega
    have hapair := hp ((⊥, false) : I × Bool)
    have hset : (univ.filter fun e => sourceSlot (a e) = (⊥ : I)) =
        univ.filter fun e => a e = (⊥, false) := by
      ext e
      have htop := ha_top e
      rcases h : a e with ⟨i, t⟩
      cases t <;> by_cases hi : i = ⊥ <;>
        simp_all [sourceSlot, bot_ne_top, Ne.symm bot_ne_top]
    rw [hset]
    omega
  · by_cases hjtop : j = ⊤
    · subst hjtop
      have hbpair : (univ.filter fun e => b e = ((⊥, true) : I × Bool)).card = 0 := by
        have hle := pair_card_le_first b ⊥ true
        omega
      have hapair := hp ((⊥, true) : I × Bool)
      have hset : (univ.filter fun e => sourceSlot (a e) = (⊤ : I)) =
          univ.filter fun e => a e = (⊥, true) := by
        ext e
        have htop := ha_top e
        rcases h : a e with ⟨i, t⟩
        cases t <;> by_cases hi : i = ⊥ <;>
          simp_all [sourceSlot, bot_ne_top, Ne.symm bot_ne_top]
      rw [hset]
      omega
    · have hset : (univ.filter fun e => sourceSlot (a e) = j) =
          univ.filter fun e => (a e).1 = j := by
        have hbotj : (⊥ : I) ≠ j := Ne.symm hjbot
        have htopj : (⊤ : I) ≠ j := Ne.symm hjtop
        ext e
        have htop := ha_top e
        rcases h : a e with ⟨i, t⟩
        cases t <;> by_cases hi : i = ⊥ <;>
          simp_all [sourceSlot, bot_ne_top, Ne.symm bot_ne_top]
      rw [hset, ha]
      simp [hjbot, hjtop]

omit [Fintype I] [DecidableEq E] in
private lemma target_fibers (q : ℕ) (a b : E → I × Bool)
    (ha : ∀ i, (univ.filter fun e => (a e).1 = i).card =
      if i = ⊥ then 2 * q else if i = ⊤ then 0 else q)
    (hb : ∀ i, (univ.filter fun e => (b e).1 = i).card =
      if i = ⊥ then 0 else if i = ⊤ then 2 * q else q)
    (hp : ∀ p : I × Bool,
      (univ.filter fun e => a e = p).card + (univ.filter fun e => b e = p).card = q)
    (halt : ∀ e, (a e).1 < (b e).1) (j : I) :
    (univ.filter fun e => targetSlot (b e) = j).card = q := by
  have hb_bot (e : E) : (b e).1 ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le (halt e))
  have ha_top : (univ.filter fun e => (a e).1 = (⊤ : I)).card = 0 := by
    simpa [Ne.symm bot_ne_top] using ha ⊤
  by_cases hjbot : j = ⊥
  · subst hjbot
    have hapair : (univ.filter fun e => a e = ((⊤, false) : I × Bool)).card = 0 := by
      have hle := pair_card_le_first a ⊤ false
      omega
    have hbpair := hp ((⊤, false) : I × Bool)
    have hset : (univ.filter fun e => targetSlot (b e) = (⊥ : I)) =
        univ.filter fun e => b e = (⊤, false) := by
      ext e
      have hbot := hb_bot e
      rcases h : b e with ⟨i, t⟩
      cases t <;> by_cases hi : i = ⊤ <;>
        simp_all [targetSlot, bot_ne_top, Ne.symm bot_ne_top]
    rw [hset]
    omega
  · by_cases hjtop : j = ⊤
    · subst hjtop
      have hapair : (univ.filter fun e => a e = ((⊤, true) : I × Bool)).card = 0 := by
        have hle := pair_card_le_first a ⊤ true
        omega
      have hbpair := hp ((⊤, true) : I × Bool)
      have hset : (univ.filter fun e => targetSlot (b e) = (⊤ : I)) =
          univ.filter fun e => b e = (⊤, true) := by
        ext e
        have hbot := hb_bot e
        rcases h : b e with ⟨i, t⟩
        cases t <;> by_cases hi : i = ⊤ <;>
          simp_all [targetSlot, bot_ne_top, Ne.symm bot_ne_top]
      rw [hset]
      omega
    · have hset : (univ.filter fun e => targetSlot (b e) = j) =
          univ.filter fun e => (b e).1 = j := by
        have hbotj : (⊥ : I) ≠ j := Ne.symm hjbot
        have htopj : (⊤ : I) ≠ j := Ne.symm hjtop
        ext e
        have hbot := hb_bot e
        rcases h : b e with ⟨i, t⟩
        cases t <;> by_cases hi : i = ⊤ <;>
          simp_all [targetSlot, bot_ne_top, Ne.symm bot_ne_top]
      rw [hset, hb]
      simp [hjbot, hjtop]

/-- A matching and the choice of the other port give two lists with the same totals. -/
theorem assignment (q : ℕ) (a b : E → I × Bool)
    (halt : ∀ e, (a e).1 < (b e).1)
    (ha : ∀ i, (univ.filter fun e => (a e).1 = i).card =
      if i = ⊥ then 2 * q else if i = ⊤ then 0 else q)
    (hb : ∀ i, (univ.filter fun e => (b e).1 = i).card =
      if i = ⊥ then 0 else if i = ⊤ then 2 * q else q)
    (hp : ∀ p : I × Bool,
      (univ.filter fun e => a e = p).card + (univ.filter fun e => b e = p).card = q) :
    ∃ (Q P : (Fin q × I) ≃ E) (σ : Fin q → Equiv.Perm I),
      (∀ r j, (a (Q (r, j))).1 = TightChain.src j) ∧
      (∀ r j, (a (P (r, j))).1 = TightChain.src j) ∧
      (∀ r j, (b (Q (r, j))).1 = TightChain.dst (σ r j)) ∧
      (∀ r j, TightChain.dst (σ r j) = ⊤ →
        (b (Q (r, j))).2 = decide (σ r j = ⊤)) ∧
      (∀ r j, TightChain.src j = ⊥ →
        (a (P (r, j))).2 = decide (j = ⊤)) ∧
      (∀ r i, i ≠ ⊥ → i ≠ ⊤ →
        (a (P (r, i))).2 = !(b (Q (r, (σ r).symm i))).2) := by
  obtain ⟨c, hcA, hcB⟩ := CutParityLaw.regular_coloring q
    (fun e => sourceSlot (a e)) (fun e => targetSlot (b e))
    (source_fibers q a b ha hb hp halt) (target_fibers q a b ha hb hp halt)
  let qfun : Fin q × I → E := fun x => Classical.choose (hcA x.2 x.1)
  have hqA (r : Fin q) (j : I) : sourceSlot (a (qfun (r, j))) = j :=
    (Classical.choose_spec (hcA j r)).1.1
  have hqc (r : Fin q) (j : I) : c (qfun (r, j)) = r :=
    (Classical.choose_spec (hcA j r)).1.2
  have hqfun : Function.Bijective qfun := by
    constructor
    · rintro ⟨r, i⟩ ⟨s, j⟩ he
      have hi : i = j := by
        calc
          i = sourceSlot (a (qfun (r, i))) := (hqA r i).symm
          _ = sourceSlot (a (qfun (s, j))) := congrArg (fun e => sourceSlot (a e)) he
          _ = j := hqA s j
      have hr : r = s := by
        calc
          r = c (qfun (r, i)) := (hqc r i).symm
          _ = c (qfun (s, j)) := congrArg c he
          _ = s := hqc s j
      exact Prod.ext hr hi
    · intro e
      let r := c e
      let j := sourceSlot (a e)
      refine ⟨(r, j), ?_⟩
      symm
      exact (Classical.choose_spec (hcA j r)).2 e ⟨rfl, rfl⟩
  let Q : (Fin q × I) ≃ E := Equiv.ofBijective qfun hqfun
  have hQA (r : Fin q) (j : I) : sourceSlot (a (Q (r, j))) = j := hqA r j
  have hQc (r : Fin q) (j : I) : c (Q (r, j)) = r := hqc r j
  let sfun (r : Fin q) (j : I) := targetSlot (b (Q (r, j)))
  have hsfun (r : Fin q) : Function.Bijective (sfun r) := by
    apply (Fintype.bijective_iff_injective_and_card (sfun r)).2
    refine ⟨?_, by simp⟩
    intro i j hij
    have he : Q (r, i) = Q (r, j) := by
      exact (Classical.choose_spec (hcB (sfun r i) r)).2 (Q (r, i))
        ⟨rfl, hQc r i⟩ |>.trans
          ((Classical.choose_spec (hcB (sfun r i) r)).2 (Q (r, j))
            ⟨hij.symm, hQc r j⟩).symm
    exact congrArg Prod.snd (Q.injective he)
  let σ : Fin q → Equiv.Perm I := fun r => Equiv.ofBijective (sfun r) (hsfun r)
  have hσ (r : Fin q) (j : I) : σ r j = targetSlot (b (Q (r, j))) := rfl
  have ha_top (e : E) : (a e).1 ≠ ⊤ := ne_top_of_lt (halt e)
  have hb_bot (e : E) : (b e).1 ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le (halt e))
  have hQAfirst (r : Fin q) (j : I) : (a (Q (r, j))).1 = TightChain.src j := by
    calc
      (a (Q (r, j))).1 = TightChain.src (sourceSlot (a (Q (r, j)))) :=
        (sourceSlot_src _ (ha_top _)).symm
      _ = TightChain.src j := congrArg TightChain.src (hQA r j)
  have hQBfirst (r : Fin q) (j : I) :
      (b (Q (r, j))).1 = TightChain.dst (σ r j) := by
    rw [hσ]
    exact (targetSlot_dst _ (hb_bot _)).symm
  have hQBtip (r : Fin q) (j : I) (h : TightChain.dst (σ r j) = ⊤) :
      (b (Q (r, j))).2 = decide (σ r j = ⊤) := by
    have htop : (b (Q (r, j))).1 = ⊤ := (hQBfirst r j).trans h
    simpa [hσ] using targetSlot_tip (b (Q (r, j))) htop
  have hQinverse (e : E) : Q (c e, sourceSlot (a e)) = e := by
    exact (Classical.choose_spec (hcA (sourceSlot (a e)) (c e))).2 e ⟨rfl, rfl⟩ |>.symm
  let incoming (r : Fin q) (i : I) : E := Q (r, (σ r).symm i)
  have hincomingSlot (r : Fin q) (i : I) : targetSlot (b (incoming r i)) = i := by
    change targetSlot (b (Q (r, (σ r).symm i))) = i
    rw [← hσ]
    simp
  have hincomingCard (i : I) (hiBot : i ≠ ⊥) (hiTop : i ≠ ⊤) (t : Bool) :
      (univ.filter fun r => (b (incoming r i)).2 = t).card =
        (univ.filter fun e => b e = (i, t)).card := by
    apply Finset.card_bij (fun r _ => incoming r i)
    · intro r hr
      apply mem_filter.mpr
      refine ⟨mem_univ _, Prod.ext ?_ (mem_filter.mp hr).2⟩
      have hfirst := targetSlot_dst (b (incoming r i)) (hb_bot _)
      rw [hincomingSlot r i] at hfirst
      simpa [TightChain.dst, hiBot] using hfirst.symm
    · intro r _ s _ hrs
      have hc : r = s := by
        calc
          r = c (incoming r i) := by
            change r = c (Q (r, (σ r).symm i))
            exact (hQc _ _).symm
          _ = c (incoming s i) := congrArg c hrs
          _ = s := by
            change c (Q (s, (σ s).symm i)) = s
            exact hQc _ _
      exact hc
    · intro e he
      have heb : b e = (i, t) := (mem_filter.mp he).2
      let r : Fin q := c e
      let j : I := sourceSlot (a e)
      have hQe : Q (r, j) = e := hQinverse e
      have hsigma : σ r j = i := by
        rw [hσ, hQe, heb]
        simp [targetSlot, hiTop]
      refine ⟨r, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · have hinv : (σ r).symm i = j := by
          rw [← hsigma]
          simp
        rw [show incoming r i = e by
          change Q (r, (σ r).symm i) = e
          rw [hinv, hQe]]
        exact congrArg Prod.snd heb
      · change incoming r i = e
        change Q (r, (σ r).symm i) = e
        have hinv : (σ r).symm i = j := by
          rw [← hsigma]
          simp
        rw [hinv, hQe]
  let need : Fin q × I → I × Bool := fun x =>
    if TightChain.src x.2 = ⊥ then
      (⊥, decide (x.2 = ⊤))
    else
      (TightChain.src x.2, !(b (incoming x.1 x.2)).2)
  have hneedFirst (r : Fin q) (j : I) : (need (r, j)).1 = TightChain.src j := by
    by_cases h : TightChain.src j = ⊥ <;> simp [need, h]
  have hsrcInterior {i j : I} (hiBot : i ≠ ⊥) (hiTop : i ≠ ⊤)
      (h : TightChain.src j = i) : j = i := by
    by_cases hj : j = ⊤
    · subst hj
      simp [TightChain.src, bot_ne_top] at h
      exact False.elim (hiBot h.symm)
    · simpa [TightChain.src, hj] using h
  have hneedCard (p : I × Bool) :
      (univ.filter fun x => need x = p).card = (univ.filter fun e => a e = p).card := by
    rcases p with ⟨i, t⟩
    by_cases hiBot : i = ⊥
    · subst hiBot
      have hbFirst : (univ.filter fun e => (b e).1 = (⊥ : I)).card = 0 := by
        simpa using hb ⊥
      have hbPair : (univ.filter fun e => b e = ((⊥, t) : I × Bool)).card = 0 := by
        have hle := pair_card_le_first b ⊥ t
        omega
      have haPair := hp ((⊥, t) : I × Bool)
      have htip {j : I} (hsrc : TightChain.src j = ⊥)
          (hbit : decide (j = ⊤) = t) : j = if t then ⊤ else ⊥ := by
        cases t
        · have hj : j ≠ ⊤ := by
            intro hj
            simp [hj] at hbit
          simpa [TightChain.src, hj] using hsrc
        · have hj : j = ⊤ := by
            by_contra hj
            simp [hj] at hbit
          simp [hj]
      have hleft : (univ.filter fun x => need x = ((⊥, t) : I × Bool)).card = q := by
        calc
          _ = (univ : Finset (Fin q)).card := by
            apply Finset.card_bij (fun x _ => x.1)
            · intro x _
              exact mem_univ _
            · intro x hx y hy hxy
              have hx' := (mem_filter.mp hx).2
              have hy' := (mem_filter.mp hy).2
              have hxsrc : TightChain.src x.2 = ⊥ := by
                exact (hneedFirst x.1 x.2).symm.trans (congrArg Prod.fst hx')
              have hysrc : TightChain.src y.2 = ⊥ := by
                exact (hneedFirst y.1 y.2).symm.trans (congrArg Prod.fst hy')
              have hxbit : decide (x.2 = ⊤) = t := by
                simpa [need, hxsrc] using congrArg Prod.snd hx'
              have hybit : decide (y.2 = ⊤) = t := by
                simpa [need, hysrc] using congrArg Prod.snd hy'
              exact Prod.ext hxy ((htip hxsrc hxbit).trans (htip hysrc hybit).symm)
            · intro r _
              let j : I := if t then ⊤ else ⊥
              refine ⟨(r, j), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
              cases t <;> simp [j, need, TightChain.src, bot_ne_top, Ne.symm bot_ne_top]
          _ = q := by simp
      rw [hleft]
      rw [hbPair, add_zero] at haPair
      exact haPair.symm
    · by_cases hiTop : i = ⊤
      · subst hiTop
        have haFirst : (univ.filter fun e => (a e).1 = (⊤ : I)).card = 0 := by
          simpa [Ne.symm bot_ne_top] using ha ⊤
        have haPair : (univ.filter fun e => a e = ((⊤, t) : I × Bool)).card = 0 := by
          have hle := pair_card_le_first a ⊤ t
          omega
        have hleft : (univ.filter fun x => need x = ((⊤, t) : I × Bool)) = ∅ := by
          apply eq_empty_iff_forall_not_mem.mpr
          intro x hx
          have hfirst := congrArg Prod.fst (mem_filter.mp hx).2
          rw [hneedFirst] at hfirst
          exact TightChain.src_ne_top x.2 hfirst
        rw [hleft, card_empty, haPair]
      · have hleft : (univ.filter fun x => need x = ((i, t) : I × Bool)).card =
            (univ.filter fun r => (!(b (incoming r i)).2) = t).card := by
          apply Finset.card_bij (fun x _ => x.1)
          · intro x hx
            have heq := (mem_filter.mp hx).2
            have hj : x.2 = i := hsrcInterior hiBot hiTop
              ((hneedFirst x.1 x.2).symm.trans (congrArg Prod.fst heq))
            have hsrc : TightChain.src i ≠ ⊥ := by
              simpa [TightChain.src, hiTop] using hiBot
            exact mem_filter.mpr ⟨mem_univ _, by
              simpa [need, hsrc, hj] using congrArg Prod.snd heq⟩
          · intro x _ y _ hxy
            have hx := (mem_filter.mp ‹x ∈ univ.filter fun x => need x = (i, t)›).2
            have hy := (mem_filter.mp ‹y ∈ univ.filter fun x => need x = (i, t)›).2
            have hxj : x.2 = i := hsrcInterior hiBot hiTop
              ((hneedFirst x.1 x.2).symm.trans (congrArg Prod.fst hx))
            have hyj : y.2 = i := hsrcInterior hiBot hiTop
              ((hneedFirst y.1 y.2).symm.trans (congrArg Prod.fst hy))
            exact Prod.ext hxy (hxj.trans hyj.symm)
          · intro r hr
            refine ⟨(r, i), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
            have hsrc : TightChain.src i ≠ ⊥ := by
              simpa [TightChain.src, hiTop] using hiBot
            apply Prod.ext
            · simp [need, hsrc, TightChain.src, hiBot, hiTop]
            · simpa [need, hsrc] using (mem_filter.mp hr).2
        have hbSplit :
            (univ.filter fun e => b e = ((i, false) : I × Bool)).card +
              (univ.filter fun e => b e = ((i, true) : I × Bool)).card = q := by
          let sf := univ.filter fun e => b e = ((i, false) : I × Bool)
          let st := univ.filter fun e => b e = ((i, true) : I × Bool)
          have hd : Disjoint sf st := by
            rw [Finset.disjoint_left]
            intro e hef het
            have hf := (mem_filter.mp hef).2
            have ht := (mem_filter.mp het).2
            simp_all
          have hu : sf ∪ st = univ.filter fun e => (b e).1 = i := by
            ext e
            rcases he : b e with ⟨j, u⟩
            cases u <;> simp [sf, st, he]
          rw [← card_union_of_disjoint hd, hu, hb]
          simp [hiBot, hiTop]
        rw [hleft]
        cases t
        · rw [show (univ.filter fun r => (!(b (incoming r i)).2) = false) =
              univ.filter fun r => (b (incoming r i)).2 = true by
                ext r
                cases (b (incoming r i)).2 <;> simp]
          rw [hincomingCard i hiBot hiTop true]
          have hpair := hp ((i, false) : I × Bool)
          omega
        · rw [show (univ.filter fun r => (!(b (incoming r i)).2) = true) =
              univ.filter fun r => (b (incoming r i)).2 = false by
                ext r
                cases (b (incoming r i)).2 <;> simp]
          rw [hincomingCard i hiBot hiTop false]
          have hpair := hp ((i, true) : I × Bool)
          omega
  let fibers : ∀ p : I × Bool,
      {x : Fin q × I // need x = p} ≃ {e : E // a e = p} := fun p =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact hneedCard p)
  let P : (Fin q × I) ≃ E := Equiv.ofFiberEquiv fibers
  have hP (r : Fin q) (j : I) : a (P (r, j)) = need (r, j) :=
    Equiv.ofFiberEquiv_map fibers (r, j)
  refine ⟨Q, P, σ, hQAfirst, ?_, hQBfirst, hQBtip, ?_, ?_⟩
  · intro r j
    rw [hP]
    exact hneedFirst r j
  · intro r j hsrc
    rw [hP]
    simp [need, hsrc]
  · intro r i hiBot hiTop
    rw [hP]
    have hsrc : TightChain.src i ≠ ⊥ := by
      simpa [TightChain.src, hiTop] using hiBot
    simp [need, hsrc, incoming]

#print axioms assignment

end

end Spine
