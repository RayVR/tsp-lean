import ManyPairs.Frequencies
import ManyPairs.Count

/-!
# A parity sample with marks at the vertices of degree four
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]

/-- Select one low-frequency state. Its complement meets each marked pair. -/
theorem terminal_sample (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (h3 : ∀ f, boundary g f = 3 → ∀ x : V,
      (∃ u w, u ≠ x ∧ w ≠ x ∧ f u ≠ f w) →
      2 ≤ ∑ e ∈ univ \ star g x, jump (f (g e).1) (f (g e).2))
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (hdeg : ∀ j, (star g (v j)).card = 4)
    (A R : Finset E) (hM : ∀ j, M j ⊆ A) (hR : R ⊆ A) :
    ∃ Z : Finset E, EvenState g Z ∧
      (∀ j, (Zᶜ ∩ M j).Nonempty) ∧
      3 * (Zᶜ.card + 2 * (R ∩ Z).card) ≤
        Fintype.card E + A.card + 2 * R.card := by
  have hcut_card (f : V → Bool) :
      boundary g f = (univ.filter fun e ↦ f (g e).1 ≠ f (g e).2).card := by
    simp only [boundary, card_filter, ne_eq, jump, ite_not]
  have hno_three (j : J) (f : V → Bool) (e : E) (he : e ∉ M j)
      (hf : (univ.filter fun a ↦ f (g a).1 ≠ f (g a).2) = insert e (M j)) : False := by
    let C := univ.filter fun a ↦ f (g a).1 ≠ f (g a).2
    have hC : C = insert e (M j) := hf
    have hboundary : boundary g f = 3 := by
      rw [hcut_card, hf, card_insert_of_not_mem he, (hm j).2]
    have hn : PathSubtour.Nonconstant f := by
      have hec : e ∈ univ.filter fun a ↦ f (g a).1 ≠ f (g a).2 := by
        rw [hf]
        exact mem_insert_self e (M j)
      exact ⟨_, _, (mem_filter.mp hec).2⟩
    by_cases haway : ∃ u w, u ≠ v j ∧ w ≠ v j ∧ f u ≠ f w
    · have hout := h3 f hboundary (v j) haway
      have hsub : C \ star g (v j) ⊆ {e} := by
        intro a ha
        obtain ⟨haC, haS⟩ := mem_sdiff.mp ha
        rw [hC] at haC
        rcases mem_insert.mp haC with rfl | haM
        · simp
        exact (haS ((hm j).1 haM)).elim
      have hcard :
          (C \ star g (v j)).card ≤ 1 := by
        exact (card_le_card hsub).trans (by simp)
      have heq : (∑ a ∈ univ \ star g (v j), jump (f (g a).1) (f (g a).2)) =
          (C \ star g (v j)).card := by
        have hjump (a : E) : jump (f (g a).1) (f (g a).2) =
            if f (g a).1 ≠ f (g a).2 then 1 else 0 := by
          simp [jump]
        simp_rw [hjump]
        rw [← sum_filter]
        rw [sum_const, smul_eq_mul, mul_one]
        apply congrArg card
        ext a
        simp only [C, mem_filter, mem_sdiff, mem_univ, true_and]
        exact and_comm
      rw [heq] at hout
      omega
    · push_neg at haway
      have hs := star_of_constant_away hl (v j) f hn haway
      have hfour : boundary g f = 4 := by
        rw [hcut_card, ← hs, hdeg j]
      omega
  let b (e : E) := if e ∈ A then 1 else 2
  obtain ⟨q, hq, X, heven, hfreq, hodd⟩ := many_pairs_small hl
    (fun f hn ↦ le_trans (by decide) (hc f hn)) v M hm hd b
    (fun e ↦ by unfold b; split <;> omega)
    (fun f hf e he ↦ by have := hc f ⟨_, _, he⟩; omega)
    (fun j f hf ↦ by
      have hcard : boundary g f = 2 := by rw [hcut_card, hf, (hm j).2]
      obtain ⟨e, he⟩ := card_pos.mp (show 0 < (M j).card by rw [(hm j).2]; omega)
      rw [← hf] at he
      have := hc f ⟨_, _, (mem_filter.mp he).2⟩
      omega)
    (fun j f e he hf ↦ (hno_three j f e he hf).elim)
  have hfreqA (e : E) (he : e ∈ A) :
      (∑ i, if e ∈ X i then 1 else 0) = q := by
    simpa [b, he] using hfreq e
  have hmiss (j : J) (i : Fin (3 * q)) : (X i)ᶜ ∩ M j |>.Nonempty := by
    have hsum : (∑ k, (X k ∩ M j).card) = q * 2 := by
      have heq (k) : (X k ∩ M j).card = ∑ e ∈ M j, if e ∈ X k then 1 else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, smul_eq_mul, mul_one]
      simp_rw [heq]
      rw [sum_comm, sum_congr rfl (fun e he ↦ hfreqA e (hM j he)),
        sum_const, (hm j).2, smul_eq_mul]
      omega
    have hle (k : Fin (3 * q)) :
        (if Odd (X k ∩ M j).card then 1 else 0) ≤ (X k ∩ M j).card := by
      split
      · next h => obtain ⟨n, hn⟩ := h; omega
      exact Nat.zero_le _
    rw [nonempty_iff_ne_empty]
    intro hempty
    have hfull : M j ⊆ X i := by
      intro e heM
      by_contra heX
      have hmem : e ∈ (X i)ᶜ ∩ M j :=
        mem_inter.mpr ⟨mem_compl.mpr heX, heM⟩
      rw [hempty] at hmem
      exact not_mem_empty e hmem
    have hinter : X i ∩ M j = M j := inter_eq_right.mpr hfull
    have hlt := sum_lt_sum (s := univ) (fun k _ ↦ hle k) ⟨i, mem_univ i, by
      rw [hinter, (hm j).2]
      decide⟩
    rw [hsum, hodd j] at hlt
    omega
  have hfreqC (e : E) :
      (∑ i, if e ∈ (X i)ᶜ then 1 else 0) = q * (if e ∈ A then 2 else 1) := by
    have htotal :
        (∑ i, if e ∈ (X i)ᶜ then 1 else 0) +
            (∑ i, if e ∈ X i then 1 else 0) = 3 * q := by
      rw [← sum_add_distrib]
      calc
        (∑ i, ((if e ∈ (X i)ᶜ then 1 else 0) +
            if e ∈ X i then 1 else 0)) = ∑ _i : Fin (3 * q), 1 :=
          sum_congr rfl fun i _ ↦ by
          by_cases hi : e ∈ X i <;> simp [hi]
        _ = 3 * q := by simp
    rw [hfreq e] at htotal
    by_cases he : e ∈ A <;> simp [b, he] at htotal ⊢ <;> omega
  have hsumC : (∑ i, (X i)ᶜ.card) = q * (Fintype.card E + A.card) := by
    have hcard (i : Fin (3 * q)) :
        (X i)ᶜ.card = ∑ e, if e ∈ (X i)ᶜ then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      apply congrArg card
      ext e
      simp
    calc
      _ = ∑ i, ∑ e, if e ∈ (X i)ᶜ then 1 else 0 :=
        sum_congr rfl fun i _ ↦ hcard i
      _ = ∑ e, ∑ i, if e ∈ (X i)ᶜ then 1 else 0 := sum_comm
      _ = ∑ e, q * (if e ∈ A then 2 else 1) := sum_congr rfl fun e _ ↦ hfreqC e
      _ = q * (Fintype.card E + A.card) := by
        rw [← mul_sum]
        have heq : (∑ e : E, if e ∈ A then 2 else 1) =
            ∑ e : E, (1 + if e ∈ A then 1 else 0) := by
          apply sum_congr rfl
          intro e _
          by_cases he : e ∈ A <;> simp [he]
        rw [heq, sum_add_distrib]
        simp [← sum_filter]
  have hsumR : (∑ i, (R ∩ X i).card) = q * R.card := by
    have heq (i) : (R ∩ X i).card = ∑ e ∈ R, if e ∈ X i then 1 else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]
    simp_rw [heq]
    rw [sum_comm, sum_congr rfl (fun e he ↦ hfreqA e (hR he)), sum_const,
      smul_eq_mul, mul_comm]
  have havg :
      (∑ i, 3 * ((X i)ᶜ.card + 2 * (R ∩ X i).card)) ≤
        ∑ _i : Fin (3 * q), (Fintype.card E + A.card + 2 * R.card) := by
    calc
      _ = 3 * ((∑ i, (X i)ᶜ.card) + 2 * ∑ i, (R ∩ X i).card) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
      _ = 3 * q * (Fintype.card E + A.card + 2 * R.card) := by
        rw [hsumC, hsumR]
        ring
      _ = ∑ _i : Fin (3 * q), (Fintype.card E + A.card + 2 * R.card) := by
        simp [mul_assoc]
      _ ≤ _ := le_rfl
  letI : Nonempty (Fin (3 * q)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le
    (univ_nonempty : (univ : Finset (Fin (3 * q))).Nonempty) havg
  exact ⟨X i, heven i, fun j ↦ hmiss j i, hi⟩

#print axioms terminal_sample

end
end RailBridge.Paired
