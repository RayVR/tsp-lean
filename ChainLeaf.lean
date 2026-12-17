import ChainMarks

/-!
Symmetry and row identities remove each unrooted terminal-chain moment.
-/

namespace TerminalChains

open Finset OddConditioning

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The marked support contains terminals, selected endpoints, and their fixed partners. -/
def support (τ : V → V) (A : Finset V) (S : Finset (V × V)) : Finset V :=
  A ∪ covered S ∪ (covered S).image τ

omit [Fintype V] in
private theorem mem_support_of_mem_A {τ : V → V} {A : Finset V} {S : Finset (V × V)}
    {x : V} (hx : x ∈ A) : x ∈ support τ A S := by
  simp [support, hx]

omit [Fintype V] in
private theorem mem_support_of_mem_covered {τ : V → V} {A : Finset V}
    {S : Finset (V × V)} {x : V} (hx : x ∈ covered S) : x ∈ support τ A S := by
  simp [support, hx]

omit [Fintype V] in
private theorem mem_support_of_mate {τ : V → V} {A : Finset V}
    {S : Finset (V × V)} {x : V} (hx : x ∈ covered S) : τ x ∈ support τ A S := by
  simp only [support, mem_union, mem_image]
  exact Or.inr ⟨x, hx, rfl⟩

private def rank (τ : V → V) (A : Finset V) (S : Finset (V × V)) : ℕ :=
  S.card * (Fintype.card V + 1) + (support τ A S).card

private theorem rank_lt_of_card_lt (τ : V → V) (A : Finset V)
    {R S : Finset (V × V)} (h : R.card < S.card) : rank τ A R < rank τ A S := by
  have hsupp : (support τ A R).card < Fintype.card V + 1 := by
    exact lt_of_le_of_lt (card_le_univ _) (Nat.lt_succ_self _)
  calc
    rank τ A R < R.card * (Fintype.card V + 1) + (Fintype.card V + 1) := by
      exact Nat.add_lt_add_left hsupp _
    _ = (R.card + 1) * (Fintype.card V + 1) := by ring
    _ ≤ S.card * (Fintype.card V + 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_iff.mpr h)
    _ ≤ rank τ A S := Nat.le_add_right _ _

private theorem rank_lt_of_support_lt (τ : V → V) (A : Finset V)
    {R S : Finset (V × V)} (hc : R.card = S.card)
    (hs : (support τ A R).card < (support τ A S).card) :
    rank τ A R < rank τ A S := by
  simp only [rank, hc]
  exact Nat.add_lt_add_left hs _

omit [Fintype V] in
private theorem support_closed {τ : V → V} {A : Finset V}
    (hτ : Function.Involutive τ) (hA : ∀ x ∈ A, τ x ∈ A)
    (S : Finset (V × V)) : ∀ x ∈ support τ A S, τ x ∈ support τ A S := by
  intro x hx
  simp only [support, mem_union, mem_image] at hx ⊢
  rcases hx with (hx | hx) | ⟨y, hy, rfl⟩
  · exact Or.inl (Or.inl (hA x hx))
  · exact Or.inr ⟨x, hx, rfl⟩
  · exact Or.inl (Or.inr (by simpa [hτ y] using hy))

private theorem part_subset_pair {τ : V → V} (hτ : Function.Involutive τ)
    (S : Finset (V × V)) {v : V}
    (hv : v ∉ covered S) (hu : τ v ∉ covered S) :
    part τ S v ⊆ {v, τ v} := by
  intro x hx
  have hlink := mem_part.mp hx
  let f : V → Bool := fun z => decide (z = v ∨ z = τ v)
  have hf : Respects τ S f := by
    constructor
    · intro z
      simp only [f, decide_eq_decide]
      constructor
      · rintro (rfl | hz)
        · exact Or.inr rfl
        · subst z
          exact Or.inl (hτ v)
      · rintro (hz | hz)
        · exact Or.inr ((hτ z).symm.trans (congrArg τ hz))
        · exact Or.inl (hτ.injective hz)
    · intro e he
      have h1v : e.1 ≠ v := fun h => hv (mem_covered.mpr ⟨e.2, Or.inl (h ▸ he)⟩)
      have h2v : e.2 ≠ v := fun h => hv (mem_covered.mpr ⟨e.1, Or.inr (h ▸ he)⟩)
      have h1u : e.1 ≠ τ v := fun h => hu (mem_covered.mpr ⟨e.2, Or.inl (h ▸ he)⟩)
      have h2u : e.2 ≠ τ v := fun h => hu (mem_covered.mpr ⟨e.1, Or.inr (h ▸ he)⟩)
      simp [f, h1v, h2v, h1u, h2u]
  have hxv := hlink f hf
  have hvtrue : f v = true := by simp [f]
  have : f x = true := hxv.symm.trans hvtrue
  simpa [f] using this

private theorem exists_free_unrooted {τ : V → V} {A : Finset V}
    (hτ : Function.Involutive τ) {S : Finset (V × V)}
    (hvalid : Valid τ S) (hroot : ¬ Rooted τ A S) :
    ∃ v, v ∉ A ∧ v ∉ covered S ∧ τ v ∈ covered S := by
  unfold Rooted at hroot
  push_neg at hroot
  obtain ⟨e, heS, heA⟩ := hroot
  obtain ⟨v, hvFree⟩ := hvalid.2 e.1
  have hvPart : v ∈ part τ S e.1 := (mem_sdiff.mp hvFree).1
  have hvLink : Linked τ S e.1 v := mem_part.mp hvPart
  have hvA : v ∉ A := by
    intro hv
    exact heA v hv ((linked_equiv τ S).symm hvLink)
  have hvCov : v ∉ covered S := (mem_sdiff.mp hvFree).2
  have huCov : τ v ∈ covered S := by
    by_contra hu
    have hsub := part_subset_pair hτ S hvCov hu
    have hePart : e.1 ∈ part τ S v :=
      mem_part.mpr ((linked_equiv τ S).symm hvLink)
    have hePair := hsub hePart
    have heCov : e.1 ∈ covered S := mem_covered.mpr ⟨e.2, Or.inl heS⟩
    simp only [mem_insert, mem_singleton] at hePair
    rcases hePair with rfl | hePair
    · exact hvCov heCov
    · exact hu (hePair ▸ heCov)
  exact ⟨v, hvA, hvCov, huCov⟩

/-- Each moment vanishes when unrooted chains have full relabeling symmetry. -/
theorem all_zero {τ : V → V} (hτ : Function.Involutive τ)
    (A : Finset V) (hA : ∀ x ∈ A, τ x ∈ A)
    (hfixed : ∀ x, τ x = x → x ∈ A)
    (D : Finset (V × V) → ℝ) (d : ℕ)
    (hinvalid : ∀ S, ¬ Valid τ S → D S = 0)
    (hroot : ∀ S, Rooted τ A S → S.card ≤ d → D S = 0)
    (hswap : ∀ S u v, D (insert (u, v) S) = D (insert (v, u) S))
    (hrow : ∀ S, S.card < d → ∀ u, ∑ v, D (insert (u, v) S) = D S)
    (hinvariant : ∀ σ : Equiv.Perm V, σ ∈ symmetry τ →
      (∀ a ∈ A, σ a = a) → ∀ S, D (S.image (σ.prodCongr σ)) = D S) :
    ∀ S, S.card ≤ d → D S = 0 := by
  let μ : Finset (V × V) → ℕ := rank τ A
  intro S
  apply (measure μ).wf.induction S (C := fun T => T.card ≤ d → D T = 0)
  intro S ih hSd
  by_cases hvalid : Valid τ S
  · by_cases hrooted : Rooted τ A S
    · exact hroot S hrooted hSd
    · obtain ⟨v, hvA, hvS, huS⟩ := exists_free_unrooted hτ hvalid hrooted
      let u := τ v
      obtain ⟨w, hedge⟩ : ∃ w, (u, w) ∈ S ∨ (w, u) ∈ S := by
        simpa [u] using mem_covered.mp huS
      set q : V × V := if (w, u) ∈ S then (w, u) else (u, w) with hqdef
      have hqS : q ∈ S := by
        rw [hqdef]
        split_ifs with h
        · exact h
        · exact hedge.resolve_right h
      let R := S.erase q
      have hSR : insert q R = S := insert_erase hqS
      have hRsub : R ⊆ S := erase_subset _ _
      have hOrient : D (insert (w, u) R) = D S := by
        by_cases hwu : (w, u) ∈ S
        · have hq : q = (w, u) := hqdef.trans (if_pos hwu)
          rw [hq] at hSR
          exact congrArg D hSR
        · have hq : q = (u, w) := hqdef.trans (if_neg hwu)
          rw [hq] at hSR
          have hs := hswap R u w
          rw [hSR] at hs
          exact hs.symm
      have main : D S = 0 := by
        have hRcard : R.card < S.card := by
          dsimp only [R]
          exact card_erase_lt_of_mem hqS
        have hμR : μ R < μ S := rank_lt_of_card_lt τ A hRcard
        have hRle : R.card ≤ d := by omega
        have hDR : D R = 0 := ih R hμR hRle
        have hvalid' : Valid τ (insert q R) := hSR.symm ▸ hvalid
        have hold : q ∉ R := not_mem_erase _ _
        rcases matching_insert_old_or_free hvalid'.1 with hold' | hrev | hfree
        · exact absurd hold' hold
        · by_cases hwu : (w, u) ∈ S
          · have hq : q = (w, u) := hqdef.trans (if_pos hwu)
            change (q.2, q.1) ∈ R at hrev
            have hrev' : (u, w) ∈ R := by
              rw [hq] at hrev
              exact hrev
            have hs := hswap R w u
            rw [insert_eq_of_mem hrev'] at hs
            linarith
          · have hq : q = (u, w) := hqdef.trans (if_neg hwu)
            change (q.2, q.1) ∈ R at hrev
            have hrev' : (w, u) ∈ R := by
              rw [hq] at hrev
              exact hrev
            rw [insert_eq_of_mem hrev'] at hOrient
            linarith
        · have hfree' : w ∉ covered R ∧ u ∉ covered R := by
            change q.1 ∉ covered R ∧ q.2 ∉ covered R at hfree
            by_cases hwu : (w, u) ∈ S
            · have hq : q = (w, u) := hqdef.trans (if_pos hwu)
              rw [hq] at hfree
              exact hfree
            · have hq : q = (u, w) := hqdef.trans (if_neg hwu)
              rw [hq] at hfree
              exact hfree.symm
          have hwR : w ∉ covered R := hfree'.1
          have huR : u ∉ covered R := hfree'.2
          have hvR : v ∉ covered R := fun hv => hvS
            (covered_subset hRsub hv)
          have hwu_ne : w ≠ u := by
            rcases hedge with huw | hwu
            · exact (hvalid.1.1 (u, w) huw).symm
            · exact hvalid.1.1 (w, u) hwu
          have hwS : w ∈ covered S := by
            rcases hedge with huw | hwu
            · exact mem_covered.mpr ⟨u, Or.inr huw⟩
            · exact mem_covered.mpr ⟨u, Or.inl hwu⟩
          let B := support τ A R ∪ {w, τ w}
          have hBclosed : ∀ x ∈ B, τ x ∈ B := by
            intro x hx
            simp only [B, mem_union, mem_insert, mem_singleton] at hx ⊢
            rcases hx with hx | rfl | rfl
            · exact Or.inl (support_closed hτ hA R x hx)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl (hτ w))
          have hBfixed : ∀ x, τ x = x → x ∈ B := by
            intro x hx
            exact mem_union_left _ (mem_support_of_mem_A (hfixed x hx))
          have huA : u ∉ A := by
            intro hu
            apply hvA
            have := hA u hu
            simpa [u, hτ v] using this
          have huImage : u ∉ (covered R).image τ := by
            intro hu
            obtain ⟨z, hz, hzu⟩ := mem_image.mp hu
            apply hvR
            have : z = v := by
              apply hτ.injective
              simpa [u, hτ v] using hzu
            simpa [this] using hz
          have huv : u ≠ v := by
            intro huv
            apply hvA
            apply hfixed v
            simpa [u] using huv
          have hvw : v ≠ w := fun hvw => hvS (hvw ▸ hwS)
          have huTw : u ≠ τ w := by
            intro h
            apply hvw
            apply hτ.injective
            simpa [u, hτ v] using h
          have huB : u ∉ B := by
            simp only [B, support, mem_union, mem_image, mem_insert, mem_singleton,
              not_or]
            have huImage' : ¬ ∃ a ∈ covered R, τ a = u := by
              simpa only [mem_image] using huImage
            exact ⟨⟨⟨huA, huR⟩, huImage'⟩, hwu_ne.symm, huTw⟩
          have hvImage : v ∉ (covered R).image τ := by
            intro hv
            obtain ⟨z, hz, hzv⟩ := mem_image.mp hv
            apply huR
            have : z = u := by
              apply hτ.injective
              simpa [u, hτ v] using hzv
            simpa [this] using hz
          have hvTw : v ≠ τ w := by
            intro h
            apply hwu_ne
            apply hτ.injective
            simpa [u, hτ v] using h.symm
          have hvB : v ∉ B := by
            simp only [B, support, mem_union, mem_image, mem_insert, mem_singleton,
              not_or]
            have hvImage' : ¬ ∃ a ∈ covered R, τ a = v := by
              simpa only [mem_image] using hvImage
            exact ⟨⟨⟨hvA, hvR⟩, hvImage'⟩, hvw, hvTw⟩
          have hBsub : B ⊂ support τ A S := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro x hx
              simp only [B, mem_union, mem_insert, mem_singleton] at hx
              rcases hx with hx | rfl | rfl
              · simp only [support, mem_union, mem_image] at hx ⊢
                rcases hx with (hx | hx) | ⟨z, hz, rfl⟩
                · exact Or.inl (Or.inl hx)
                · exact Or.inl (Or.inr (covered_subset hRsub hx))
                · exact Or.inr ⟨z,
                    covered_subset hRsub hz,
                    rfl⟩
              · exact mem_union_left _ (mem_union_right _ hwS)
              · exact mem_support_of_mate hwS
            · intro heq
              apply hvB
              rw [heq]
              have hvSupp := mem_support_of_mate (τ := τ) (A := A) huS
              simpa [u, hτ v] using hvSupp
          have hBcard : B.card < (support τ A S).card := card_lt_card hBsub
          have hsmall (x : V) (hx : x ∈ B) : D (insert (w, x) R) = 0 := by
            let T := insert (w, x) R
            have hTcard : T.card ≤ S.card := by
              dsimp only [T]
              calc
                (insert (w, x) R).card ≤ R.card + 1 := card_insert_le _ _
                _ = S.card := by rw [← hSR, card_insert_of_not_mem hold]
            have hRB : ∀ {z}, z ∈ support τ A R → z ∈ B := fun hz =>
              mem_union_left _ hz
            have hwB : w ∈ B := by simp [B]
            have hTsupp : support τ A T ⊆ B := by
              intro z hz
              simp only [support, mem_union, mem_image] at hz
              rcases hz with (hz | hz) | ⟨q, hq, rfl⟩
              · exact hRB (mem_support_of_mem_A hz)
              · rw [covered_insert] at hz
                simp only [mem_insert] at hz
                rcases hz with rfl | rfl | hz
                · exact hwB
                · exact hx
                · exact hRB (mem_support_of_mem_covered hz)
              · rw [covered_insert] at hq
                simp only [mem_insert] at hq
                rcases hq with hqw | hqx | hq
                · rw [hqw]
                  exact hBclosed w hwB
                · rw [hqx]
                  exact hBclosed x hx
                · exact hRB (mem_support_of_mate hq)
            have hμT : μ T < μ S := by
              have hTsuppCard := card_le_card hTsupp
              dsimp only [μ]
              by_cases hcardEq : T.card = S.card
              · exact rank_lt_of_support_lt τ A hcardEq
                  (lt_of_le_of_lt hTsuppCard hBcard)
              · exact rank_lt_of_card_lt τ A (lt_of_le_of_ne hTcard hcardEq)
            exact ih T hμT (hTcard.trans hSd)
          have houtside (x : V) (hx : x ∉ B) :
              D (insert (w, x) R) = D (insert (w, u) R) := by
            obtain ⟨σ, hσ, hσB, hσu⟩ := exists_outside_perm hτ hBclosed hBfixed huB hx
            have hσA : ∀ a ∈ A, σ a = a := by
              intro a ha
              exact hσB a (mem_union_left _ (mem_support_of_mem_A ha))
            have hσR : R.image (σ.prodCongr σ) = R := by
              calc
                R.image (σ.prodCongr σ) = R.image id := image_congr (by
                  intro q hq
                  have hq1 : q.1 ∈ B := mem_union_left _
                    (mem_support_of_mem_covered (mem_covered.mpr ⟨q.2, Or.inl hq⟩))
                  have hq2 : q.2 ∈ B := mem_union_left _
                    (mem_support_of_mem_covered (mem_covered.mpr ⟨q.1, Or.inr hq⟩))
                  apply Prod.ext <;> simp [hσB q.1 hq1, hσB q.2 hq2])
                _ = R := image_id
            have hi := hinvariant σ hσ hσA (insert (w, u) R)
            rw [image_insert, hσR] at hi
            change D (insert (σ w, σ u) R) = D (insert (w, u) R) at hi
            rw [hσB w (by simp [B]), hσu] at hi
            exact hi
          have hpoint (x : V) : D (insert (w, x) R) =
              if x ∈ B then 0 else D (insert (w, u) R) := by
            by_cases hx : x ∈ B
            · rw [if_pos hx, hsmall x hx]
            · rw [if_neg hx, houtside x hx]
          have hrowR := hrow R (by omega) w
          rw [hDR] at hrowR
          have hsum : ∑ x, D (insert (w, x) R) =
              ∑ x, if x ∈ B then 0 else D (insert (w, u) R) := by
            exact sum_congr rfl fun x _ => hpoint x
          rw [hsum] at hrowR
          simp only [sum_ite, sum_const_zero, sum_const, zero_add, nsmul_eq_mul] at hrowR
          rw [hOrient] at hrowR
          have hcomp : 0 < ({x : V | x ∉ B} : Finset V).card := by
            exact card_pos.mpr ⟨u, by simp [huB]⟩
          have hcast : (({x : V | x ∉ B} : Finset V).card : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt hcomp)
          exact (mul_eq_zero.mp hrowR).resolve_left hcast
      exact main
  · exact hinvalid S hvalid

#print axioms all_zero

end TerminalChains
