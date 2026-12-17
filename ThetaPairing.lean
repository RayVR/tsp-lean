import ThetaFrame

namespace ThetaPairing

abbrev Node (G : Type) [Group G] := {v : G // v ≠ 1}

namespace Color

def reflect (k : ℕ) (i : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  if h : i.1 < 3 then i else ⟨2 * k + 3 - i.1, by omega⟩

lemma reflect_involutive (k : ℕ) : Function.Involutive (reflect k) := by
  intro i
  by_cases hi : i.1 < 3
  · simp [reflect, hi]
  · have hlo : 3 ≤ 2 * k + 3 - i.1 := by omega
    have hhi : 2 * k + 3 - i.1 < 2 * k + 1 := by omega
    simp only [reflect, hi, dite_false]
    rw [dif_neg (by omega : ¬2 * k + 3 - i.1 < 3)]
    apply Fin.ext
    change 2 * k + 3 - (2 * k + 3 - i.1) = i.1
    omega

lemma reflect_fixed_iff (k : ℕ) (i : Fin (2 * k + 1)) :
    reflect k i = i ↔ i.1 < 3 := by
  by_cases hi : i.1 < 3
  · simp [reflect, hi]
  · simp only [reflect, hi, dite_false, iff_false]
    intro heq
    have hval := congrArg Fin.val heq
    change 2 * k + 3 - i.1 = i.1 at hval
    omega

def pairing {D : ℕ} (k : ℕ) (hD : D = 2 * k + 1) : Fin D → Fin D :=
  fun i => Fin.cast hD.symm (reflect k (Fin.cast hD i))

lemma pairing_involutive {D : ℕ} (k : ℕ) (hD : D = 2 * k + 1) :
    Function.Involutive (pairing k hD) := by
  intro i
  apply Fin.ext
  have h := congrArg Fin.val (reflect_involutive k (Fin.cast hD i))
  simpa [pairing] using h

lemma pairing_fixed_iff {D : ℕ} (k : ℕ) (hD : D = 2 * k + 1)
    (i : Fin D) : pairing k hD i = i ↔ i.1 < 3 := by
  change Fin.cast hD.symm (reflect k (Fin.cast hD i)) = i ↔ _
  constructor
  · intro h
    have hval := congrArg Fin.val h
    have hreflect : reflect k (Fin.cast hD i) = Fin.cast hD i := by
      apply Fin.ext
      simpa using hval
    exact (reflect_fixed_iff k _).mp hreflect
  · intro h
    apply Fin.ext
    have hreflect := (reflect_fixed_iff k (Fin.cast hD i)).mpr h
    simpa using congrArg Fin.val hreflect

end Color

section

variable {G : Type} [Group G] [DecidableEq G]
variable {D k : ℕ}

def sigma (g : Fin D → G) (hne : ∀ i, g i ≠ 1)
    (hD : D = 2 * k + 1)
    (x : Node G × Fin D) : Node G × Fin D :=
  if hnormal : x.1.1 * g x.2 ≠ 1 then
    (⟨x.1.1 * g x.2, hnormal⟩, x.2)
  else
    let j := Color.pairing k hD x.2
    (⟨g j, hne j⟩, j)

omit [DecidableEq G] in
private lemma node_eq_generator (g : Fin D → G) (hinv : ∀ i, g i * g i = 1)
    (x : Node G × Fin D) (h : x.1.1 * g x.2 = 1) : x.1.1 = g x.2 := by
  calc
    x.1.1 = x.1.1 * 1 := by simp
    _ = x.1.1 * (g x.2 * g x.2) := by rw [hinv]
    _ = (x.1.1 * g x.2) * g x.2 := by rw [mul_assoc]
    _ = g x.2 := by rw [h, one_mul]

theorem normal (g : Fin D → G) (hne : ∀ i, g i ≠ 1)
    (hD : D = 2 * k + 1) (x : Node G × Fin D)
    (h : x.1.1 * g x.2 ≠ 1) :
    sigma g hne hD x = (⟨x.1.1 * g x.2, h⟩, x.2) := by
  simp [sigma, h]

theorem exceptional_eq (g : Fin D → G) (hne : ∀ i, g i ≠ 1)
    (hD : D = 2 * k + 1) (x : Node G × Fin D)
    (h : x.1.1 * g x.2 = 1) :
    sigma g hne hD x =
      (⟨g (Color.pairing k hD x.2), hne _⟩, Color.pairing k hD x.2) := by
  simp [sigma, h]

theorem exceptional (g : Fin D → G) (hinv : ∀ i, g i * g i = 1)
    (hne : ∀ i, g i ≠ 1) (hD : D = 2 * k + 1)
    (x : Node G × Fin D) (h : x.1.1 * g x.2 = 1) :
    (sigma g hne hD x).1.1 * g (sigma g hne hD x).2 = 1 := by
  rw [exceptional_eq g hne hD x h]
  exact hinv _

theorem inv (g : Fin D → G) (hinv : ∀ i, g i * g i = 1)
    (hne : ∀ i, g i ≠ 1) (hD : D = 2 * k + 1) :
    Function.Involutive (sigma g hne hD) := by
  intro x
  by_cases h : x.1.1 * g x.2 = 1
  · have hx : x.1.1 = g x.2 := node_eq_generator g hinv x h
    have hj : g (Color.pairing k hD x.2) * g (Color.pairing k hD x.2) = 1 :=
      hinv _
    rw [exceptional_eq g hne hD x h]
    rw [exceptional_eq g hne hD _ hj]
    have hc := Color.pairing_involutive k hD x.2
    apply Prod.ext
    · apply Subtype.ext
      simpa [hc] using hx.symm
    · exact hc
  · have hback : (x.1.1 * g x.2) * g x.2 ≠ 1 := by
      rw [mul_assoc, hinv, mul_one]
      exact x.1.2
    rw [normal g hne hD x h, normal g hne hD _ hback]
    apply Prod.ext
    · apply Subtype.ext
      simp [mul_assoc, hinv]
    · rfl

theorem proper (g : Fin D → G) (hinv : ∀ i, g i * g i = 1)
    (hne : ∀ i, g i ≠ 1) (hinj : Function.Injective g)
    (hD : D = 2 * k + 1) (x : Node G × Fin D)
    (hfirst : (sigma g hne hD x).1 = x.1) : sigma g hne hD x = x := by
  by_cases h : x.1.1 * g x.2 = 1
  · have hx : x.1.1 = g x.2 := node_eq_generator g hinv x h
    have hs := exceptional_eq g hne hD x h
    have hg : g (Color.pairing k hD x.2) = g x.2 := by
      rw [hs] at hfirst
      exact (congrArg Subtype.val hfirst).trans hx
    have hc : Color.pairing k hD x.2 = x.2 := hinj hg
    rw [hs]
    apply Prod.ext
    · apply Subtype.ext
      simpa [hc] using hx.symm
    · exact hc
  · have hs := normal g hne hD x h
    rw [hs] at hfirst
    have hg : x.1.1 * g x.2 = x.1.1 := congrArg Subtype.val hfirst
    have gone : g x.2 = 1 := by
      calc
        g x.2 = x.1.1⁻¹ * (x.1.1 * g x.2) := by simp
        _ = x.1.1⁻¹ * x.1.1 := by rw [hg]
        _ = 1 := by simp
    exact (hne x.2 gone).elim

private lemma fixed_iff (g : Fin D → G) (hinv : ∀ i, g i * g i = 1)
    (hne : ∀ i, g i ≠ 1) (hD : D = 2 * k + 1)
    (x : Node G × Fin D) :
    sigma g hne hD x = x ↔ x.1.1 = g x.2 ∧ x.2.1 < 3 := by
  constructor
  · intro hs
    by_cases h : x.1.1 * g x.2 = 1
    · have hx := node_eq_generator g hinv x h
      have heq := exceptional_eq g hne hD x h
      rw [heq] at hs
      have hc : Color.pairing k hD x.2 = x.2 := congrArg Prod.snd hs
      exact ⟨hx, (Color.pairing_fixed_iff k hD x.2).mp hc⟩
    · have heq := normal g hne hD x h
      rw [heq] at hs
      have hg : x.1.1 * g x.2 = x.1.1 :=
        congrArg (fun y => y.1.1) hs
      have : g x.2 = 1 := by
        calc
          g x.2 = x.1.1⁻¹ * (x.1.1 * g x.2) := by simp
          _ = x.1.1⁻¹ * x.1.1 := by rw [hg]
          _ = 1 := by simp
      exact (hne x.2 this).elim
  · rintro ⟨hx, hi⟩
    have hproduct : x.1.1 * g x.2 = 1 := by rw [hx, hinv]
    have hc := (Color.pairing_fixed_iff k hD x.2).mpr hi
    rw [exceptional_eq g hne hD x hproduct]
    apply Prod.ext
    · apply Subtype.ext
      simpa [hc] using hx.symm
    · exact hc

theorem three [Fintype G] (g : Fin D → G) (hinv : ∀ i, g i * g i = 1)
    (hne : ∀ i, g i ≠ 1) (hD : D = 2 * k + 1) (hk : 1 ≤ k) :
    (ThetaFrame.tips (sigma g hne hD) Finset.univ).card = 3 := by
  let small : Finset (Fin D) := Finset.univ.filter fun i => i.1 < 3
  let tip : Fin D → Node G × Fin D := fun i => (⟨g i, hne i⟩, i)
  have htips : ThetaFrame.tips (sigma g hne hD) Finset.univ = small.image tip := by
    ext x
    constructor
    · intro hx
      have hfixed : sigma g hne hD x = x := by simpa [ThetaFrame.tips] using hx
      have hs := (fixed_iff g hinv hne hD x).mp hfixed
      apply Finset.mem_image.mpr
      refine ⟨x.2, ?_, ?_⟩
      · simp [small, hs.2]
      · apply Prod.ext
        · apply Subtype.ext
          exact hs.1.symm
        · rfl
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi3 : i.1 < 3 := by simpa [small] using hi
      simp only [ThetaFrame.tips, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_self, true_and]
      exact (fixed_iff g hinv hne hD (tip i)).mpr ⟨rfl, hi3⟩
  have h3D : 3 ≤ D := by omega
  let e : {i // i ∈ small} ≃ Fin 3 :=
    { toFun := fun i => ⟨i.1.1, by
        have hi := i.2
        simp only [small, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi⟩
      invFun := fun i => ⟨⟨i.1, i.2.trans_le h3D⟩, by simp [small, i.2]⟩
      left_inv := by intro i; apply Subtype.ext; apply Fin.ext; rfl
      right_inv := by intro i; apply Fin.ext; rfl }
  have hsmall : small.card = 3 := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr e).trans (Fintype.card_fin 3)
  rw [htips]
  have htip : Function.Injective tip := by
    intro i j hij
    exact congrArg Prod.snd hij
  rw [Finset.card_image_iff.mpr htip.injOn, hsmall]

#print axioms inv
#print axioms proper
#print axioms three

end

end ThetaPairing
