import CayleyLarge
import CayleyColors
import CayleySmall
import SmallInvolutions
import ThetaPairing

namespace ThetaFrame

def Robust {H I : Type} [DecidableEq H] [Fintype H] [DecidableEq I] [Fintype I]
    (B : ℕ) (σ : H × I → H × I) : Prop :=
  ∀ f : H × I → Bool,
    (changes σ f).card < 4 →
    (Finset.univ.filter (fun v : H => ∃ i j : I, f (v, i) ≠ f (v, j))).card + 3 ≤ B →
    ∃ b, ((Finset.univ.filter fun x => f x ≠ b).image Prod.fst).card ≤ B

private lemma small_generator_ne_one (D R : ℕ) (hR : 1 ≤ R) (i : Fin D) :
    SmallInvolutions.generator D R i ≠ 1 := by
  have hfree := SmallInvolutions.no_short_relation
    (D := D) (R := R) (l := [i]) (by simp) (by simp) (by simp [hR])
  simpa using hfree

private lemma small_generator_injective (D R : ℕ) (hR : 2 ≤ R) :
    Function.Injective (SmallInvolutions.generator D R) := by
  intro i j hij
  by_contra hne
  have hfree := SmallInvolutions.no_short_relation
    (D := D) (R := R) (l := [i, j]) (by simpa using hne) (by simp) (by simp [hR])
  apply hfree
  simp [hij, SmallInvolutions.generator_sq]

theorem exists_wide_small (B k : ℕ) (hk : 4 * B + 8 ≤ 2 * k + 1) :
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H)
      (σ : H × Fin (2 * k + 1) → H × Fin (2 * k + 1)),
      Wide B σ ∧
        Robust B σ ∧
        Fintype.card H ≤ (6 * (2 * k + 2)) ^ (8 * (B + 3)) := by
  let D := 2 * k + 1
  let R := B + 2
  let G := SmallInvolutions.Group D R
  letI : Fintype G := inferInstance
  letI : DecidableEq G := Classical.decEq G
  let g : Fin D → G := SmallInvolutions.generator D R
  have hinv : ∀ i, g i * g i = 1 := by
    intro i
    exact SmallInvolutions.generator_sq D R i
  have hne : ∀ i, g i ≠ 1 := by
    intro i
    exact small_generator_ne_one D R (by simp [R]) i
  have hinj : Function.Injective g :=
    small_generator_injective D R (by simp [R])
  have hgen : Subgroup.closure (Set.range g) = ⊤ :=
    SmallInvolutions.generators_span D R
  let H := ThetaPairing.Node G
  letI : Fintype H := inferInstance
  let σ : H × Fin D → H × Fin D := ThetaPairing.sigma g hne rfl
  have hinvσ : Function.Involutive σ := ThetaPairing.inv g hinv hne rfl
  have hnormal : ∀ x : H × Fin D, x.1.val * g x.2 ≠ 1 →
      (σ x).1.val = x.1.val * g x.2 ∧ (σ x).2 = x.2 := by
    intro x hx
    have hs := ThetaPairing.normal g hne rfl x hx
    constructor
    · exact congrArg (fun y => y.1.val) hs
    · simpa [σ] using congrArg (fun y => y.2) hs
  have hspecial : ∀ x : H × Fin D, x.1.val * g x.2 = 1 →
      (σ x).1.val * g (σ x).2 = 1 := by
    intro x hx
    exact ThetaPairing.exceptional g hinv hne rfl x hx
  have hproper : ∀ x : H × Fin D, (σ x).1 = x.1 → σ x = x := by
    intro x hx
    exact ThetaPairing.proper g hinv hne hinj rfl x hx
  have hthree : (tips σ Finset.univ).card = 3 :=
    ThetaPairing.three g hinv hne rfl (by omega)
  have hlarge : ∀ A : Finset H, A.Nonempty → A ≠ Finset.univ →
      2 * B + 4 ≤ (outside σ A).card :=
    CayleyLarge.large g hinv hne hinj hgen σ hinvσ hnormal (by simpa [D] using hk)
  have hfree : ∀ l : List (Fin D), l.Chain' (· ≠ ·) → l ≠ [] → l.length ≤ R →
      (l.map g).prod ≠ 1 := by
    intro l hl hneList hlength
    exact SmallInvolutions.no_short_relation hl hneList hlength
  have hsmall : ∀ A : Finset H, A.Nonempty → A.card ≤ B →
      (inside σ A).card + 2 ≤ 2 * A.card ∧
      (inside σ A).card + 2 * (tips σ A).card ≤ 2 * A.card :=
    CayleySmall.small g hinv hfree (by omega) σ hinvσ hnormal hspecial
  have hwide : Wide B σ :=
    { inv := hinvσ
      proper := hproper
      three := hthree
      large := hlarge
      small := hsmall }
  have hrobust : Robust B σ := by
    intro f hc hm
    exact CayleyColors.majority g hinv hne hinj hgen σ hnormal
      (by simpa [D] using hk) f hc hm
  have hHcard : Fintype.card H ≤ Fintype.card G :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hGcard := SmallInvolutions.card_group_exp_le D R
  refine ⟨H, inferInstance, inferInstance, σ, hwide, hrobust, ?_⟩
  exact hHcard.trans (by simpa [D, R] using hGcard)

#print axioms exists_wide_small

end ThetaFrame
