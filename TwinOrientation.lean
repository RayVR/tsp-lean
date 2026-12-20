import OrientHall
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# An orientation across twin pairs

Two colors suffice for the union of two matchings.
A maximal auxiliary family meets each nontrivial component.
-/

namespace RailBridge

open Finset DirectedGap EvenComplements
open scoped BigOperators

noncomputable section

private theorem zmod_two_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hlt := z.val_lt
  have hz : z.val = 0 ∨ z.val = 1 := by omega
  rcases hz with hz | hz
  · left
    rw [← ZMod.natCast_zmod_val z, hz]
    rfl
  · right
    rw [← ZMod.natCast_zmod_val z, hz]
    rfl

private theorem endpoint_count_local {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (ends : E → V × V)
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (S : Finset E) :
    (∑ v, (S.filter fun e ↦ Incident ends e v).card) = 2 * S.card := by
  simp_rw [card_filter]
  rw [← sum_comm]
  calc
    (∑ e ∈ S, ∑ v, if Incident ends e v then 1 else 0) =
        ∑ e ∈ S, 2 := by
      apply sum_congr rfl
      intro e _
      rw [show (∑ v, if Incident ends e v then 1 else 0) =
        ({(ends e).1, (ends e).2} : Finset V).card by
          rw [← card_filter]
          congr 1
          ext v
          simp [Incident, eq_comm]]
      simp [hloop e]
    _ = 2 * S.card := by simp [mul_comm]

/-- Two matchings on the same vertex set have a common proper coloring. -/
theorem two_matchings_color {V E F : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (A : E → V × V) (B : F → V × V)
    (hAloop : ∀ e, (A e).1 ≠ (A e).2) (hBloop : ∀ e, (B e).1 ≠ (B e).2)
    (hAone : ∀ x e f, Incident A e x → Incident A f x → e = f)
    (hBone : ∀ x e f, Incident B e x → Incident B f x → e = f) :
    ∃ t : V → Bool, (∀ e, t (A e).1 ≠ t (A e).2) ∧
      ∀ e, t (B e).1 ≠ t (B e).2 := by
  classical
  let K := E ⊕ F
  let ends : K → V × V := Sum.elim A B
  let L : (V → ZMod 2) →ₗ[ZMod 2] (K → ZMod 2) :=
    { toFun := fun z q ↦ z (ends q).1 + z (ends q).2
      map_add' := by
        intro x y
        ext q
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro c x
        ext q
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let R := LinearMap.range L
  have hone : (fun _ : K ↦ (1 : ZMod 2)) ∈ R := by
    apply (Submodule.Quotient.mk_eq_zero R).mp
    apply (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp
    intro φ
    let ψ := φ.comp R.mkQ
    have hz (z : V → ZMod 2) : ψ (L z) = 0 := by
      change φ (R.mkQ (L z)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).mpr
        (LinearMap.mem_range_self L z), map_zero]
    let c : K → ZMod 2 := fun q ↦ ψ (Pi.single q 1)
    have hdecomp (z : K → ZMod 2) : z = ∑ q, z q • Pi.single q 1 := by
      ext q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single q]
      · simp [Pi.single_apply]
      · intro b _ hb
        simp [Pi.single_apply, hb]
      · simp
    have hmap (z : K → ZMod 2) : ψ z = ∑ q, z q * c q := by
      calc
        ψ z = ψ (∑ q, z q • Pi.single q 1) := congrArg ψ (hdecomp z)
        _ = ∑ q, ψ (z q • Pi.single q 1) := by rw [map_sum]
        _ = ∑ q, z q * c q := by
          apply sum_congr rfl
          intro q _
          simp [c, smul_eq_mul]
    have hvertex (x : V) :
        (∑ e, if Incident A e x then c (Sum.inl e) else 0) +
          (∑ e, if Incident B e x then c (Sum.inr e) else 0) = 0 := by
      have h := hz (Pi.single x 1)
      rw [hmap] at h
      have htermA (e : E) :
          (if (A e).1 = x then c (Sum.inl e) else 0) +
              (if (A e).2 = x then c (Sum.inl e) else 0) =
            if Incident A e x then c (Sum.inl e) else 0 := by
        unfold Incident
        by_cases h₁ : (A e).1 = x
        · by_cases h₂ : (A e).2 = x
          · exact (hAloop e (h₁.trans h₂.symm)).elim
          · simp [h₁, h₂]
        · by_cases h₂ : (A e).2 = x
          · simp [h₁, h₂]
          · have h₁' : x ≠ (A e).1 := Ne.symm h₁
            have h₂' : x ≠ (A e).2 := Ne.symm h₂
            simp [h₁, h₂, h₁', h₂']
      have htermB (e : F) :
          (if (B e).1 = x then c (Sum.inr e) else 0) +
              (if (B e).2 = x then c (Sum.inr e) else 0) =
            if Incident B e x then c (Sum.inr e) else 0 := by
        unfold Incident
        by_cases h₁ : (B e).1 = x
        · by_cases h₂ : (B e).2 = x
          · exact (hBloop e (h₁.trans h₂.symm)).elim
          · simp [h₁, h₂]
        · by_cases h₂ : (B e).2 = x
          · simp [h₁, h₂]
          · have h₁' : x ≠ (B e).1 := Ne.symm h₁
            have h₂' : x ≠ (B e).2 := Ne.symm h₂
            simp [h₁, h₂, h₁', h₂']
      rw [Fintype.sum_sum_type] at h
      change
        (∑ e : E, ((Pi.single x 1 : V → ZMod 2) (A e).1 +
          (Pi.single x 1 : V → ZMod 2) (A e).2) *
          c (Sum.inl e)) +
        (∑ e : F, ((Pi.single x 1 : V → ZMod 2) (B e).1 +
          (Pi.single x 1 : V → ZMod 2) (B e).2) *
          c (Sum.inr e)) = 0 at h
      simp only [Pi.single_apply, add_mul, ite_mul, one_mul, zero_mul] at h
      simp_rw [htermA, htermB] at h
      exact h
    let PA := univ.filter fun e ↦ c (Sum.inl e) ≠ 0
    let PB := univ.filter fun e ↦ c (Sum.inr e) ≠ 0
    have hbit (z : ZMod 2) (hz : z ≠ 0) : z = 1 := by
      exact (zmod_two_cases z).resolve_left hz
    have hcardA (x : V) : (PA.filter fun e ↦ Incident A e x).card ≤ 1 := by
      rw [card_le_one]
      intro e he f hf
      exact hAone x e f (mem_filter.mp he).2 (mem_filter.mp hf).2
    have hcardB (x : V) : (PB.filter fun e ↦ Incident B e x).card ≤ 1 := by
      rw [card_le_one]
      intro e he f hf
      exact hBone x e f (mem_filter.mp he).2 (mem_filter.mp hf).2
    have hlocal (x : V) :
        (PA.filter fun e ↦ Incident A e x).card =
          (PB.filter fun e ↦ Incident B e x).card := by
      have hv := hvertex x
      have hA : (∑ e, if Incident A e x then c (Sum.inl e) else 0) =
          ((PA.filter fun e ↦ Incident A e x).card : ZMod 2) := by
        simp only [PA, filter_filter, mem_univ, true_and]
        rw [card_filter]
        push_cast
        apply sum_congr rfl
        intro e _
        by_cases hi : Incident A e x <;> by_cases hc : c (Sum.inl e) = 0
        · simp [hi, hc]
        · simp [hi, hc, hbit _ hc]
        · simp [hi, hc]
        · simp [hi, hc]
      have hB : (∑ e, if Incident B e x then c (Sum.inr e) else 0) =
          ((PB.filter fun e ↦ Incident B e x).card : ZMod 2) := by
        simp only [PB, filter_filter, mem_univ, true_and]
        rw [card_filter]
        push_cast
        apply sum_congr rfl
        intro e _
        by_cases hi : Incident B e x <;> by_cases hc : c (Sum.inr e) = 0
        · simp [hi, hc]
        · simp [hi, hc, hbit _ hc]
        · simp [hi, hc]
        · simp [hi, hc]
      rw [hA, hB] at hv
      have hbits (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
          (h : (a : ZMod 2) + b = 0) : a = b := by
        have ha' : a = 0 ∨ a = 1 := by omega
        have hb' : b = 0 ∨ b = 1 := by omega
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> norm_num at h ⊢
      exact hbits _ _ (hcardA x) (hcardB x) hv
    have hcountA := endpoint_count_local A hAloop PA
    have hcountB := endpoint_count_local B hBloop PB
    have hcards : PA.card = PB.card := by
      have hsum :
          (∑ x, (PA.filter fun e ↦ Incident A e x).card) =
            ∑ x, (PB.filter fun e ↦ Incident B e x).card := by
        exact sum_congr rfl fun x _ ↦ hlocal x
      omega
    change ψ (fun _ : K ↦ (1 : ZMod 2)) = 0
    rw [hmap]
    have hsumA : (∑ e, c (Sum.inl e)) = (PA.card : ZMod 2) := by
      simp only [PA]
      rw [card_filter]
      push_cast
      apply sum_congr rfl
      intro e _
      by_cases hc : c (Sum.inl e) = 0
      · simp [hc]
      · simp [hc, hbit _ hc]
    have hsumB : (∑ e, c (Sum.inr e)) = (PB.card : ZMod 2) := by
      simp only [PB]
      rw [card_filter]
      push_cast
      apply sum_congr rfl
      intro e _
      by_cases hc : c (Sum.inr e) = 0
      · simp [hc]
      · simp [hc, hbit _ hc]
    rw [Fintype.sum_sum_type]
    simp only [one_mul]
    rw [hsumA, hsumB, hcards]
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [← two_mul, htwo, zero_mul]
  obtain ⟨z, hz⟩ := hone
  let t : V → Bool := fun x ↦ decide (z x = 1)
  have hneBit (a b : ZMod 2) (h : a + b = 1) : decide (a = 1) ≠ decide (b = 1) := by
    have ha := zmod_two_cases a
    have hb := zmod_two_cases b
    have htwo : (2 : ZMod 2) = 0 := by decide
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [htwo]
  refine ⟨t, fun e ↦ ?_, fun e ↦ ?_⟩
  · have h := congr_fun hz (Sum.inl e)
    change z (A e).1 + z (A e).2 = 1 at h
    exact hneBit _ _ h
  · have h := congr_fun hz (Sum.inr e)
    change z (B e).1 + z (B e).2 = 1 at h
    exact hneBit _ _ h

/-- One orientation gives the two colors in each port component. -/
theorem twin_orientation {V : Type} [Fintype V] [DecidableEq V]
    (M : V → V) (hm : Function.Involutive M) (hn : ∀ x, M x ≠ x)
    (G : V × Bool → V × Bool) (hg : Function.Involutive G)
    (hne : ∀ j, j.1 ≠ (G j).1) :
    ∃ t : V → Bool, (∀ x, t (M x) ≠ t x) ∧
      ∀ u : V → Bool, (∀ j : V × Bool, u j.1 = u (G j).1) →
        ∀ b : Bool, (∀ x, u x = true → t x = b) →
          ∀ x, u x = false := by
  classical
  let edgeAt (j : V × Bool) (x : V) := j.1 = x ∨ (G j).1 = x
  let good (P : Finset (V × Bool)) :=
    ∀ j ∈ P, ∀ k ∈ P, ∀ x, edgeAt j x → edgeAt k x → j = k
  let family := univ.powerset.filter good
  have hfamily : family.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨by simp, ?_⟩⟩
    intro j hj
    simp at hj
  obtain ⟨P, hPfamily, hmax⟩ := exists_max_image family card hfamily
  have hPgood : good P := (mem_filter.mp hPfamily).2
  have hcover (j : V × Bool) :
      ∃ k ∈ P, ∃ x, edgeAt j x ∧ edgeAt k x := by
    by_contra hnone
    have hjP : j ∉ P := by
      intro hj
      apply hnone
      exact ⟨j, hj, j.1, Or.inl rfl, Or.inl rfl⟩
    have hgoodInsert : good (insert j P) := by
      intro a ha b hb x hax hbx
      rcases mem_insert.mp ha with haj | ha
      · rcases mem_insert.mp hb with hbj | hb
        · exact haj.trans hbj.symm
        · apply False.elim
          apply hnone
          exact ⟨b, hb, x, by simpa [haj] using hax, hbx⟩
      · rcases mem_insert.mp hb with hbj | hb
        · apply False.elim
          apply hnone
          exact ⟨a, ha, x, by simpa [hbj] using hbx, hax⟩
        · exact hPgood a ha b hb x hax hbx
    have hmem : insert j P ∈ family := by
      exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hgoodInsert⟩
    have hle := hmax (insert j P) hmem
    rw [card_insert_of_not_mem hjP] at hle
    omega
  let rel (x y : V) := x = y ∨ x = M y
  have hrel : Equivalence rel := by
    refine ⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩
    · intro x y hxy
      rcases hxy with rfl | hxy
      · exact Or.inl rfl
      · exact Or.inr ((congrArg M hxy).trans (hm y)).symm
    · intro x y z hxy hyz
      rcases hxy with rfl | hxy
      · exact hyz
      rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inl (hxy.trans ((congrArg M hyz).trans (hm z)))
  let s : Setoid V := ⟨rel, hrel⟩
  let Q := Quotient s
  let A : Q → V × V := fun q ↦ (Quotient.out q, M (Quotient.out q))
  have hAloop (q : Q) : (A q).1 ≠ (A q).2 := by
    simpa [A] using (hn (Quotient.out q)).symm
  have hqmk (q : Q) (x : V) (hq : Incident A q x) :
      q = Quotient.mk s x := by
    rw [← Quotient.out_eq q]
    apply Quotient.sound
    rcases hq with hq | hq
    · exact Or.inl hq.symm
    · exact Or.inr ((congrArg M hq).trans (hm _)).symm
  have hAone (x : V) (q r : Q) (hq : Incident A q x) (hr : Incident A r x) : q = r :=
    (hqmk q x hq).trans (hqmk r x hr).symm
  let B : ↑P → V × V := fun j ↦ (j.1.1, (G j.1).1)
  have hBloop (j : ↑P) : (B j).1 ≠ (B j).2 := hne j.1
  have hBone (x : V) (j k : ↑P) (hj : Incident B j x) (hk : Incident B k x) :
      j = k := by
    apply Subtype.ext
    apply hPgood j.1 j.2 k.1 k.2 x
    · rcases hj with hj | hj
      · exact Or.inl hj.symm
      · exact Or.inr hj.symm
    · rcases hk with hk | hk
      · exact Or.inl hk.symm
      · exact Or.inr hk.symm
  obtain ⟨t, htM, htP⟩ := two_matchings_color A B hAloop hBloop hAone hBone
  have htwin (x : V) : t (M x) ≠ t x := by
    let q : Q := Quotient.mk s x
    have hout : Quotient.out q = x ∨ Quotient.out q = M x := by
      exact Quotient.exact (Quotient.out_eq q)
    rcases hout with hout | hout
    · simpa [A, q, hout, hm x] using (htM q).symm
    · simpa [A, q, hout, hm x] using htM q
  refine ⟨t, htwin, ?_⟩
  intro u hu b hb x
  cases hux : u x with
  | false => rfl
  | true =>
      exfalso
      let j : V × Bool := (x, false)
      obtain ⟨k, hkP, z, hjz, hkz⟩ := hcover j
      let kp : ↑P := ⟨k, hkP⟩
      have hGj : u (G j).1 = true := by
        have h := hu (G j)
        rw [hg j] at h
        exact h.trans (by simpa [j] using hux)
      have huz : u z = true := by
        rcases hjz with hjz | hjz
        · exact (congrArg u hjz.symm).trans (by simpa [j] using hux)
        · exact (congrArg u hjz.symm).trans hGj
      have hk₁ : u k.1 = true := by
        rcases hkz with hkz | hkz
        · exact (congrArg u hkz).trans huz
        · exact (hu k).trans ((congrArg u hkz).trans huz)
      have hk₂ : u (G k).1 = true := (hu k).symm.trans hk₁
      exact (htP kp) (by simp [B, kp, hb _ hk₁, hb _ hk₂])

#print axioms RailBridge.twin_orientation

end

end RailBridge
