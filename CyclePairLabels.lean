import CyclePairPins

/-!
# Labels for a two-child connector

A permutation of the root edges suffices for each pair of child orders.
-/

namespace CutParityLaw.Cycle

open Finset

noncomputable section

private def FirstPair (j : Fin 4) : Prop := j = 0 ∨ j = 1

private def assign (p : Equiv.Perm (Fin 4)) (i x : Fin 4) : Equiv.Perm (Fin 4) :=
  p.trans (Equiv.swap (p i) x)

private theorem assign_self (p : Equiv.Perm (Fin 4)) (i x : Fin 4) :
    assign p i x i = x := by
  simp [assign]

private theorem assign_keep (p : Equiv.Perm (Fin 4)) {i j x : Fin 4}
    (hji : j ≠ i) (hjx : p j ≠ x) : assign p i x j = p j := by
  unfold assign
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne]
  · exact p.injective.ne hji
  · exact hjx

private theorem perm_three {i j k x y z : Fin 4} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ p : Equiv.Perm (Fin 4), p i = x ∧ p j = y ∧ p k = z := by
  let p₀ := assign (Equiv.refl _) i x
  let p₁ := assign p₀ j y
  let p₂ := assign p₁ k z
  have h₀i : p₀ i = x := assign_self _ _ _
  have h₁i : p₁ i = x := by
    rw [assign_keep p₀ hij (by rw [h₀i]; exact hxy),h₀i]
  have h₁j : p₁ j = y := assign_self _ _ _
  have h₂i : p₂ i = x := by
    rw [assign_keep p₁ hik (by rw [h₁i]; exact hxz),h₁i]
  have h₂j : p₂ j = y := by
    rw [assign_keep p₁ hjk (by rw [h₁j]; exact hyz),h₁j]
  exact ⟨p₂,h₂i,h₂j,assign_self _ _ _⟩

private theorem complete_zero (t f : Fin 4) (h : t ≠ f) :
    ∃ ρ : Equiv.Perm (Fin 4), ρ 1 = t ∧ ρ 3 = f ∧
      (FirstPair (ρ 0) ↔ ¬ FirstPair (ρ 3)) := by
  let r : Fin 4 := if f.1 < 2 then (if t = 2 then 3 else 2)
    else (if t = 0 then 1 else 0)
  have hrt : r ≠ t := by
    fin_cases f <;> fin_cases t <;> simp_all [r,FirstPair]
  have hrf : r ≠ f := by
    fin_cases f <;> fin_cases t <;> simp_all [r,FirstPair]
  have hr : FirstPair r ↔ ¬ FirstPair f := by
    fin_cases f <;> fin_cases t <;> simp_all [r,FirstPair]
  obtain ⟨p,hp₀,hp₁,hp₃⟩ := perm_three (i := 0) (j := 1) (k := 3)
    (x := r) (y := t) (z := f) (by decide) (by decide) (by decide) hrt hrf h
  exact ⟨p,hp₁,hp₃,by rw [hp₀,hp₃]; exact hr⟩

private theorem complete_one (t f : Fin 4) (h : t ≠ f) :
    ∃ ρ : Equiv.Perm (Fin 4), ρ 0 = t ∧ ρ 2 = f ∧
      (FirstPair (ρ 0) ↔ ¬ FirstPair (ρ 3)) := by
  let r : Fin 4 := if t.1 < 2 then (if f = 2 then 3 else 2)
    else (if f = 0 then 1 else 0)
  have hrt : r ≠ t := by
    fin_cases t <;> fin_cases f <;> simp_all [r,FirstPair]
  have hrf : r ≠ f := by
    fin_cases t <;> fin_cases f <;> simp_all [r,FirstPair]
  have hr : FirstPair t ↔ ¬ FirstPair r := by
    fin_cases t <;> fin_cases f <;> simp_all [r,FirstPair]
  obtain ⟨p,hp₀,hp₂,hp₃⟩ := perm_three (i := 0) (j := 2) (k := 3)
    (x := t) (y := f) (z := r) (by decide) (by decide) (by decide) h hrt.symm hrf.symm
  exact ⟨p,hp₀,hp₂,by rw [hp₀,hp₃]; exact hr⟩

/-- Permutations give the standard labels at the two children. -/
theorem labels {I B : Type} [Fintype I] [Fintype B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hi : Fintype.card I = 2) (hu : Function.Bijective (pinList u e))
    (hl : ∀ b, (e b).1.1 ≠ (e b).2.1) :
    ∃ (η : Fin 2 ≃ I) (β : Bool ≃ B) (ρ : Fin 2 → Equiv.Perm (Fin 4))
      (σ : Equiv.Perm (Fin 4)),
      let f (p : Fin 2 × Fin 4) := (η p.1,ρ p.1 p.2)
      (∀ i, (ρ i 0 = 0 ∨ ρ i 0 = 1) ↔ ¬ (ρ i 3 = 0 ∨ ρ i 3 = 1)) ∧
      (∀ j, u (σ j) = f (ends j)) ∧
      ∀ b, e (β b) = (f (link b).1,f (link b).2) ∨
        e (β b) = (f (link b).2,f (link b).1) := by
  classical
  have hcard := Fintype.card_congr (Equiv.ofBijective (pinList u e) hu)
  have hBcard : Fintype.card B = 2 := by
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,
      Fintype.card_bool] at hcard
    rw [hi] at hcard
    omega
  let η : Fin 2 ≃ I := Fintype.equivOfCardEq (by simpa using hi.symm)
  let β : Bool ≃ B := Fintype.equivOfCardEq (by simpa using hBcard.symm)
  have htwo (x : I) : x = η 0 ∨ x = η 1 := by
    obtain ⟨i,rfl⟩ := η.surjective x
    fin_cases i <;> simp
  have hother (b : Bool) (i : Fin 2) (h : (e (β b)).1.1 ≠ η i) :
      (e (β b)).2.1 = η i := by
    fin_cases i
    · rcases htwo (e (β b)).1.1 with h₀ | h₁
      · exact (h h₀).elim
      rcases htwo (e (β b)).2.1 with h₂ | h₂
      · exact h₂
      exact (hl (β b) (h₁.trans h₂.symm)).elim
    · rcases htwo (e (β b)).1.1 with h₀ | h₁
      · rcases htwo (e (β b)).2.1 with h₂ | h₂
        · exact (hl (β b) (h₀.trans h₂.symm)).elim
        · exact h₂
      exact (h h₁).elim
  let side (b : Bool) (i : Fin 2) : Bool :=
    if (e (β b)).1.1 = η i then false else true
  let q (b : Bool) (i : Fin 2) : Fin 4 :=
    if (e (β b)).1.1 = η i then (e (β b)).1.2 else (e (β b)).2.2
  have hport (b : Bool) (i : Fin 2) :
      pinList u e (.inr (β b,side b i)) = (η i,q b i) := by
    by_cases h : (e (β b)).1.1 = η i
    · simp only [side,q,if_pos h,pinList]
      exact Prod.ext h rfl
    · simp only [side,q,if_neg h,pinList]
      exact Prod.ext (hother b i h) rfl
  have hq (i : Fin 2) : q true i ≠ q false i := by
    intro heq
    have hp : pinList u e (.inr (β true,side true i)) =
        pinList u e (.inr (β false,side false i)) := by
      rw [hport,hport,heq]
    have hin : (β true,side true i) = (β false,side false i) :=
      Sum.inr.inj (hu.1 hp)
    have hb : β true = β false := congrArg Prod.fst hin
    exact Bool.noConfusion (β.injective hb)
  obtain ⟨ρ₀,hρ₀t,hρ₀f,hρ₀⟩ := complete_zero (q true 0) (q false 0) (hq 0)
  obtain ⟨ρ₁,hρ₁t,hρ₁f,hρ₁⟩ := complete_one (q true 1) (q false 1) (hq 1)
  let ρ : Fin 2 → Equiv.Perm (Fin 4) := ![ρ₀,ρ₁]
  let f (p : Fin 2 × Fin 4) : I × Fin 4 := (η p.1,ρ p.1 p.2)
  have hf : Function.Injective f := by
    rintro ⟨i,p⟩ ⟨j,r⟩ hpr
    have h₁ : i = j := η.injective (congrArg Prod.fst hpr)
    subst j
    have h₂ : p = r := (ρ i).injective (congrArg Prod.snd hpr)
    exact Prod.ext rfl h₂
  have hedge (b : Bool) : e (β b) = ((η 0,q b 0),(η 1,q b 1)) ∨
      e (β b) = ((η 1,q b 1),(η 0,q b 0)) := by
    by_cases h : (e (β b)).1.1 = η 0
    · left
      have hs : (e (β b)).2.1 = η 1 := by
        rcases htwo (e (β b)).2.1 with h₂ | h₂
        · exact (hl (β b) (h.trans h₂.symm)).elim
        · exact h₂
      have hnot : (e (β b)).1.1 ≠ η 1 := by
        rw [h]
        exact fun heq => by simpa using η.injective heq
      apply Prod.ext
      · exact Prod.ext h (by simp [q,h])
      · exact Prod.ext hs (by simp [q,hnot])
    · right
      have hs := hother b 0 h
      have hfirst : (e (β b)).1.1 = η 1 := by
        rcases htwo (e (β b)).1.1 with h₁ | h₁
        · exact (h h₁).elim
        · exact h₁
      apply Prod.ext
      · exact Prod.ext hfirst (by simp [q,hfirst])
      · exact Prod.ext hs (by simp [q,h])
  have hinter (b : Bool) : e (β b) = (f (link b).1,f (link b).2) ∨
      e (β b) = (f (link b).2,f (link b).1) := by
    rcases hedge b with he | he
    · left
      cases b <;> simp [f,ρ,link] at he ⊢ <;> simpa [hρ₀t,hρ₀f,hρ₁t,hρ₁f] using he
    · right
      cases b <;> simp [f,ρ,link] at he ⊢ <;> simpa [hρ₀t,hρ₀f,hρ₁t,hρ₁f] using he
  have hseparate (j : Fin 4) (b : Bool) :
      f (ends j) ≠ f (link b).1 ∧ f (ends j) ≠ f (link b).2 := by
    constructor
    · intro heq
      have hc : pinList ends link (.inl j) = pinList ends link (.inr (b,false)) := by
        simpa [pinList] using hf heq
      exact Sum.noConfusion (pins_once.1 hc)
    · intro heq
      have hc : pinList ends link (.inl j) = pinList ends link (.inr (b,true)) := by
        simpa [pinList] using hf heq
      exact Sum.noConfusion (pins_once.1 hc)
  have hroot (j : Fin 4) : ∃ r, u r = f (ends j) := by
    obtain ⟨s,hs⟩ := hu.2 (f (ends j))
    cases s with
    | inl r => exact ⟨r,hs⟩
    | inr z =>
      rcases z with ⟨b,d⟩
      have he := hinter (β.symm b)
      simp only [β.apply_symm_apply] at he
      cases d <;> simp only [pinList] at hs
      · rcases he with he | he <;> rw [he] at hs
        · exact ((hseparate j (β.symm b)).1 hs.symm).elim
        · exact ((hseparate j (β.symm b)).2 hs.symm).elim
      · rcases he with he | he <;> rw [he] at hs
        · exact ((hseparate j (β.symm b)).2 hs.symm).elim
        · exact ((hseparate j (β.symm b)).1 hs.symm).elim
  let s (j : Fin 4) := (hroot j).choose
  have hs (j : Fin 4) : u (s j) = f (ends j) := (hroot j).choose_spec
  have hsinj : Function.Injective s := by
    intro j k hjk
    have he : ends j = ends k := hf (by rw [← hs,← hs,hjk])
    exact Sum.inl.inj (pins_once.1 (by simpa [pinList] using he))
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective s
    ⟨hsinj,Finite.injective_iff_surjective.mp hsinj⟩
  refine ⟨η,β,ρ,σ,?_,?_,hinter⟩
  · intro i
    fin_cases i
    · simpa [ρ,FirstPair] using hρ₀
    · simpa [ρ,FirstPair] using hρ₁
  · intro j
    exact hs j

#print axioms labels

end
end CutParityLaw.Cycle
