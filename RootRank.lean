import RootWiring
import TriangleRemote
import TriangleOutside
import TriangleSpacing
import RootMeans
import EightRank

/-!
# Partition bounds for the open graph

Each remote internal dart is available with a probability of one third.
The nonremote darts at child labels have a total charge of at most eight.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

/-- The open internal graph obeys the partition bound of one twelfth. -/
theorem open_rank {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {D : Fin (3*k) → Finset I}
    (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (hspace : Spaced R r)
    (hstrict : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      (∀ p, f p = true → remote R r p = true) →
      (∃ p q, f p = true ∧ f q = true ∧ ¬ Same R p q) →
      4 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (ρ : Child r → Equiv.Perm (Fin 4))
    (hsize : 3 < Fintype.card I) (hk : 0 < k) (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k) (s : Fin 3) :
    PartitionBounds (fun _ : Fin (3*k) × (I → Bool) => lower (openWire R r ρ))
      (fun x => univ.filter fun p : Inner R r => rootBit R (D x.1) r s x.2 p.1 = true) law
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
    univ.filter fun p : Inner R r => rootBit R (D x.1) r s x.2 p.1 = true
  let A (x : Fin (3*k) × (I → Bool)) : Finset (Inner R r) :=
    univ.filter fun p : Inner R r =>
      remote R r p.1 = true ∧ available R (D x.1) (shift R (D x.1) r s x.2) p.1 = true
  let a (i : Child r) : ℕ :=
    2 * (univ.filter fun b : Bool => remote R r (i.1, b) = false).card
  have hn (x : Fin (3*k) × (I → Bool)) : 0 ≤ law x := by
    unfold law
    positivity
  have hA (e : Inner R r) :
      ∑ x, law x * (if e ∈ A x then (1 : ℝ) else 0) ≤ 1 / 3 := by
    by_cases hrem : remote R r e.1 = true
    · have hmean := available_mean hk hfreq R e.1
        (fun x => shift R (D x.1) r s x.2) (fun x i => shift_compl x.2 i)
      refine le_of_eq ?_
      rw [← hmean]
      refine sum_congr rfl fun x _ => ?_
      simp [A, hrem]
    · have hzero : ∑ x : Fin (3*k) × (I → Bool),
          law x * (if e ∈ A x then (1 : ℝ) else 0) = 0 := by
        apply sum_eq_zero
        intro x _
        simp [A, hrem]
      rw [hzero]
      norm_num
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
        by_cases h₁ : (R p).1 = r
        · exact Or.inl h₁
        · right
          by_contra h₂
          have hrem : remote R r p = true := by simp [remote, hpr, h₁, h₂]
          simp [hrem] at hnr
      rcases hhit with h | h
      · have hRp : R p = (r, (R p).2) := Prod.ext h rfl
        have hp_eq : p = R (R (r, (R p).2)) := by rw [← hRp, htri]
        cases hb : (R p).2
        · rw [hb] at hp_eq; simp [T, hp_eq]
        · rw [hb] at hp_eq; simp [T, hp_eq]
      · have hRRp : R (R p) = (r, (R (R p)).2) := Prod.ext h rfl
        have hp_eq : p = R (r, (R (R p)).2) := by rw [← hRRp, htri]
        cases hb : (R (R p)).2
        · rw [hb] at hp_eq; simp [T, hp_eq]
        · rw [hb] at hp_eq; simp [T, hp_eq]
    have hTcard : T.card ≤ 4 := by
      have h1 := card_insert_le (R (r, false))
        ({R (R (r, false)), R (r, true), R (R (r, true))} : Finset (I × Bool))
      have h2 := card_insert_le (R (R (r, false)))
        ({R (r, true), R (R (r, true))} : Finset (I × Bool))
      have h3 := card_insert_le (R (r, true)) ({R (R (r, true))} : Finset (I × Bool))
      have h4 : ({R (R (r, true))} : Finset (I × Bool)).card = 1 := card_singleton _
      dsimp only [T]
      omega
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
      rootBit R (D x.1) r s x.2 p = true → z p.1 = z (R p).1 := by
    intro p hp₁ hp₂ hbit
    let e : Inner R r := ⟨p, hp₁, hp₂⟩
    have he : e ∈ S x := mem_filter.mpr ⟨mem_univ e, hbit⟩
    have heq := hs e he
    rw [hzc ⟨p.1, hp₁⟩, hzc ⟨(R p).1, hp₂⟩]
    simpa [lower, openWire, e] using heq
  have htwo := two_outside hR htri (hd x.1) r s x.2 z
    (hspace.far hR htri) (hspace.near hR htri) hzr hnz hz_root
  have h4 : 4 ≤ (univ.filter fun i =>
      (remote R r (i, false) && majority R z (i, false)) ≠
        (remote R r (i, true) && majority R z (i, true))).card := by
    exact hstrict (away R r z) (away_eq htri r z)
      (fun p hp => (Bool.and_eq_true_iff.mp hp).1) htwo
  have hcharge := available_charge htri (hd x.1) (remote R r) (remote_eq htri r)
    (shift R (D x.1) r s x.2) z
    (fun p hrem hodd => by
      have hparts : p.1 ≠ r ∧ (R p).1 ≠ r ∧ (R (R p)).1 ≠ r := by
        simpa [remote] using hrem
      apply hz_root p hparts.1 hparts.2.1
      rw [rootBit_remote (hd x.1) r s x.2 hrem]
      exact hodd) h4
  have hcross_eq :
      (univ.filter fun p : I × Bool =>
        remote R r p = true ∧ available R (D x.1) (shift R (D x.1) r s x.2) p = true ∧
          z p.1 ≠ z (R p).1).card =
      ((A x).filter fun e =>
        z₀ (lower (openWire R r ρ) e).1 ≠ z₀ (lower (openWire R r ρ) e).2).card := by
    let F := (A x).filter fun e =>
      z₀ (lower (openWire R r ρ) e).1 ≠ z₀ (lower (openWire R r ρ) e).2
    have himage : F.image Subtype.val =
        univ.filter fun p : I × Bool =>
          remote R r p = true ∧ available R (D x.1) (shift R (D x.1) r s x.2) p = true ∧
            z p.1 ≠ z (R p).1 := by
      ext p
      simp only [mem_image, mem_filter, mem_univ, true_and, F, A, lower, openWire]
      constructor
      · rintro ⟨e, ⟨⟨hrem, hav⟩, hne⟩, rfl⟩
        refine ⟨hrem, hav, ?_⟩
        rw [hzc ⟨e.1.1, e.2.1⟩, hzc ⟨(R e.1).1, e.2.2⟩]
        exact hne
      · rintro ⟨hrem, hav, hne⟩
        have hparts : p.1 ≠ r ∧ (R p).1 ≠ r ∧ (R (R p)).1 ≠ r := by
          simpa [remote] using hrem
        refine ⟨⟨p, hparts.1, hparts.2.1⟩, ⟨⟨hrem, hav⟩, ?_⟩, rfl⟩
        rw [← hzc ⟨p.1, hparts.1⟩, ← hzc ⟨(R p).1, hparts.2.1⟩]
        exact hne
    rw [← himage, card_image_of_injective F Subtype.val_injective]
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
  omega

#print axioms open_rank

end
end CutParityLaw.Triangles
