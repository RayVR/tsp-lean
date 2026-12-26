import RootWiring
import TriangleOutside
import RootMeans
import EightRank
import ThreeRoot

/-!
# Partition bounds for the open graph

Each remote internal dart is available with a probability of one third.
Each nonremote internal dart uses the root matching with a probability of one third.
A cut of three labels gives two nonremote internal darts that change color.
Correlated bits suffice when a reversal of all bits reverses the new bits.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

/-- The open internal graph obeys the partition bound of one twelfth. -/
theorem open_rank {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {D : Fin (3*k) → Finset I}
    (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (ρ : Child r → Equiv.Perm (Fin 4))
    (hsize : 3 < Fintype.card I) (hk : 0 < k) (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k) (s : Fin 3)
    (φ : Fin (3*k) × (I → Bool) → I → Bool)
    (hc : ∀ x, φ (x.1, fun i => !x.2 i) = fun i => !φ x i) :
    PartitionBounds (fun _ : Fin (3*k) × (I → Bool) => lower (openWire R r ρ))
      (fun x => univ.filter fun p : Inner R r => rootBit R (D x.1) r s (φ x) p.1 = true) law
      (fun _ => 1/12) := by
  haveI : Nonempty (Child r) := by
    by_contra h
    have hall : (univ : Finset I) ⊆ {r} := by
      intro i _
      by_contra hir
      exact h ⟨⟨i, by simpa using hir⟩⟩
    have hcard := card_le_card hall
    simp only [card_univ, card_singleton] at hcard
    omega
  have hsum_child (f : I → ℕ) (hf : f r = 0) :
      ∑ i : I, f i = ∑ i : Child r, f i.1 := by
    have himg : (univ : Finset (Child r)).image Subtype.val = univ.erase r := by
      ext i
      simp only [mem_image, mem_univ, true_and, mem_erase, and_true]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ j.2, fun hi => ⟨⟨i, hi⟩, rfl⟩⟩
    rw [← Finset.add_sum_erase _ _ (mem_univ r), hf, zero_add, ← himg,
      Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
  let S (x : Fin (3*k) × (I → Bool)) : Finset (Inner R r) :=
    univ.filter fun p : Inner R r => rootBit R (D x.1) r s (φ x) p.1 = true
  let A (x : Fin (3*k) × (I → Bool)) : Finset (Inner R r) :=
    univ.filter fun p : Inner R r =>
      if remote R r p.1 = true then
        available R (D x.1) (shift R (D x.1) r s (φ x)) p.1 = true
      else r ∈ D x.1
  let a (i : Child r) : ℕ :=
    2 * (univ.filter fun b : Bool => remote R r (i.1, b) = false).card
  have hn (x : Fin (3*k) × (I → Bool)) : 0 ≤ law x := by
    unfold law
    positivity
  have hA (e : Inner R r) :
      ∑ x, law x * (if e ∈ A x then (1 : ℝ) else 0) ≤ 1 / 3 := by
    refine le_of_eq ?_
    by_cases hrem : remote R r e.1 = true
    · rw [← available_mean hk hfreq R e.1
        (fun x => shift R (D x.1) r s (φ x)) (fun x i => by
          dsimp only
          rw [hc x, shift_compl])]
      refine sum_congr rfl fun x _ => ?_
      simp [A, hrem]
    · rw [← mark_mass hk hfreq r]
      refine sum_congr rfl fun x _ => ?_
      simp [A, hrem]
  have hbudget : ∑ i : Child r, a i ≤ 8 := by
    let g (i : I) : ℕ :=
      if i = r then 0 else (univ.filter fun b : Bool => remote R r (i, b) = false).card
    have hsum_a : ∑ i : Child r, a i = 2 * ∑ i : I, g i := by
      simp only [a, ← mul_sum]
      congr 1
      rw [hsum_child g (by simp [g])]
      refine sum_congr rfl fun i _ => ?_
      simp [g, i.2]
    have hcnt : ∑ i : I, g i =
        (univ.filter fun p : I × Bool => p.1 ≠ r ∧ remote R r p = false).card := by
      rw [card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i = r
      · simp [g, hi]
      · simp only [g, hi, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
        exact card_filter _ _
    let T : Finset (I × Bool) :=
      {R (r, false), R (R (r, false)), R (r, true), R (R (r, true))}
    have hsub : (univ.filter fun p : I × Bool => p.1 ≠ r ∧ remote R r p = false) ⊆ T := by
      intro p hp
      obtain ⟨hpr, hnr⟩ := (mem_filter.mp hp).2
      have hhit : (R p).1 = r ∨ (R (R p)).1 = r := by
        by_contra h
        push_neg at h
        have hrem : remote R r p = true := by simp [remote, hpr, h.1, h.2]
        simp [hrem] at hnr
      rcases hhit with h | h
      · have hRp : R p = (r, (R p).2) := Prod.ext h rfl
        have hp_eq : p = R (R (r, (R p).2)) := by rw [← hRp, htri]
        cases hb : (R p).2 <;> (rw [hb] at hp_eq; simp [T, hp_eq])
      · have hRRp : R (R p) = (r, (R (R p)).2) := Prod.ext h rfl
        have hp_eq : p = R (r, (R (R p)).2) := by rw [← hRRp, htri]
        cases hb : (R (R p)).2 <;> (rw [hb] at hp_eq; simp [T, hp_eq])
    have hTcard : T.card ≤ 4 := by
      dsimp only [T]
      exact (card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (card_insert_le _ _).trans (by simp)
    have hle : ∑ i : I, g i ≤ 4 := by
      rw [hcnt]
      exact (card_le_card hsub).trans hTcard
    omega
  refine eight_rank (lower (openWire R r ρ)) S A law hn hA a hbudget ?_
  intro x z₀ hnc hs
  let z : I → Bool := fun i => if hi : i = r then false else z₀ ⟨i, hi⟩
  have hzr : z r = false := by simp [z]
  have hzc (i : Child r) : z i.1 = z₀ i := by simp [z, i.2]
  have hnz : ∃ i : I, z i = true := by
    obtain ⟨u, v, huv⟩ := hnc
    cases hu : z₀ u
    · cases hv : z₀ v
      · exact False.elim (huv (hu.trans hv.symm))
      · exact ⟨v.1, by rw [hzc v, hv]⟩
    · exact ⟨u.1, by rw [hzc u, hu]⟩
  have hz_root : ∀ p : I × Bool, p.1 ≠ r → (R p).1 ≠ r →
      rootBit R (D x.1) r s (φ x) p = true → z p.1 = z (R p).1 := by
    intro p hp₁ hp₂ hbit
    let e : Inner R r := ⟨p, hp₁, hp₂⟩
    have he : e ∈ S x := mem_filter.mpr ⟨mem_univ e, hbit⟩
    have heq := hs e he
    rw [hzc ⟨p.1, hp₁⟩, hzc ⟨(R p).1, hp₂⟩]
    simpa [lower, openWire, e] using heq
  let o : I → Bool := shift R (D x.1) r s (φ x)
  have hz : ∀ p, remote R r p = true → oddBit R (D x.1) o p = true → z p.1 = z (R p).1 := by
    intro p hrem hodd
    have hparts : p.1 ≠ r ∧ (R p).1 ≠ r ∧ (R (R p)).1 ≠ r := by
      simpa [remote] using hrem
    apply hz_root p hparts.1 hparts.2.1
    rw [rootBit_remote (hd x.1) r s (φ x) hrem]
    exact hodd
  obtain ⟨p₁, hp₁⟩ := one_outside hR htri h3 hsize (hd x.1) r s (φ x) z hzr hnz hz_root
  have h3cut : 3 ≤ (univ.filter fun i =>
      (remote R r (i, false) && majority R z (i, false)) ≠
        (remote R r (i, true) && majority R z (i, true))).card :=
    h3 (away R r z) (away_eq htri r z)
      ⟨p₁, (r, false), by rw [hp₁]; simp [away, remote]⟩
  let F := (A x).filter fun e =>
    z₀ (lower (openWire R r ρ) e).1 ≠ z₀ (lower (openWire R r ρ) e).2
  let Rem := univ.filter fun p : I × Bool =>
    remote R r p = true ∧ available R (D x.1) o p = true ∧ z p.1 ≠ z (R p).1
  have hRem_sub : Rem ⊆ F.image Subtype.val := by
    intro p hp
    obtain ⟨hrem, hav, hne⟩ := (mem_filter.mp hp).2
    have hparts : p.1 ≠ r ∧ (R p).1 ≠ r ∧ (R (R p)).1 ≠ r := by
      simpa [remote] using hrem
    refine mem_image.mpr ⟨⟨p, hparts.1, hparts.2.1⟩, ?_, rfl⟩
    simp only [F, A, lower, openWire, mem_filter, mem_univ, true_and, hrem, ↓reduceIte]
    refine ⟨hav, ?_⟩
    rw [← hzc ⟨p.1, hparts.1⟩, ← hzc ⟨(R p).1, hparts.2.1⟩]
    exact hne
  have hFcard : (F.image Subtype.val).card = F.card :=
    card_image_of_injective F Subtype.val_injective
  have hnonrem_eq :
      2 * (univ.filter fun p : I × Bool => remote R r p = false ∧ z p.1 = true).card =
      ∑ i ∈ univ.filter (fun i : Child r => z₀ i = true), a i := by
    simp only [a, ← mul_sum]
    congr 1
    let h (i : I) : ℕ :=
      if z i = true then (univ.filter fun b : Bool => remote R r (i, b) = false).card else 0
    have hlhs : (univ.filter fun p : I × Bool => remote R r p = false ∧ z p.1 = true).card =
        ∑ i : I, h i := by
      rw [card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      by_cases hzi : z i = true
      · simp only [h, hzi, ↓reduceIte, and_true]
        exact (card_filter _ _).symm
      · simp [h, hzi]
    rw [hlhs, hsum_child h (by simp [h, hzr]), sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp [h, hzc]
  rcases available_budget htri (hd x.1) (remote R r) (remote_eq htri r) o z hz h3cut with
      h8 | ⟨hcard, hunsep, h6⟩
  · have hle : Rem.card ≤ F.card := hFcard ▸ card_le_card hRem_sub
    change 8 ≤ Rem.card + _ at h8
    change 8 ≤ F.card + _
    omega
  · obtain ⟨hrD, hcross⟩ := three_root hR htri h3 hd hfreq hz hcard hunsep
    have hroot_mem (b : Bool) : R (r, b) ∈ F.image Subtype.val := by
      have h1 : (R (r, b)).1 ≠ r := (hR (r, b)).symm
      have h2 : (R (R (r, b))).1 ≠ r := by
        intro heq
        exact hR (R (R (r, b))) (heq.trans (congrArg Prod.fst (htri (r, b))).symm)
      have hnr : remote R r (R (r, b)) = false := by
        rw [remote_eq htri]
        simp [remote]
      refine mem_image.mpr ⟨⟨R (r, b), h1, h2⟩, ?_, rfl⟩
      simp only [F, A, lower, openWire, mem_filter, mem_univ, true_and, hnr,
        Bool.false_eq_true, ↓reduceIte]
      refine ⟨hrD, ?_⟩
      rw [← hzc ⟨(R (r, b)).1, h1⟩, ← hzc ⟨(R (R (r, b))).1, h2⟩]
      exact hcross b
    have hnot_rem (b : Bool) : R (r, b) ∉ Rem := by
      intro hp
      have hrt : remote R r (R (r, b)) = true := (mem_filter.mp hp).2.1
      rw [remote_eq htri] at hrt
      simp [remote] at hrt
    have hne01 : R (r, false) ≠ R (r, true) := by
      intro heq
      have := R.injective heq
      simp at this
    have hsub2 : insert (R (r, false)) (insert (R (r, true)) Rem) ⊆ F.image Subtype.val := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp'
      · exact hroot_mem false
      · rcases mem_insert.mp hp' with rfl | hp''
        · exact hroot_mem true
        · exact hRem_sub hp''
    have hcard2 : (insert (R (r, false)) (insert (R (r, true)) Rem)).card = Rem.card + 2 := by
      rw [card_insert_of_not_mem, card_insert_of_not_mem (hnot_rem true)]
      intro hm
      rcases mem_insert.mp hm with h | h
      · exact hne01 h
      · exact hnot_rem false h
    have hle : Rem.card + 2 ≤ F.card := by
      rw [← hcard2, ← hFcard]
      exact card_le_card hsub2
    change 6 ≤ Rem.card + _ at h6
    change 8 ≤ F.card + _
    omega

#print axioms open_rank

end
end CutParityLaw.Triangles
