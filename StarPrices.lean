import MarkedAtoms

/-!
# Prices on the four states at a vertex

State zero has one color. Each other state has two edges of each color.
The sum of the three split prices must be nonpositive.
The price of zero plus two times the median split price must also be nonpositive.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

def PriceBound (z : Fin 4 → ℝ) : Prop :=
  z 1 + z 2 + z 3 ≤ 0 ∧
  ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → z 0 + 2 * z i ≤ 0 ∨ z 0 + 2 * z j ≤ 0

/-- Nonpositive sums after each omission give an admissible price. -/
theorem PriceBound.of_omissions {z : Fin 4 → ℝ}
    (h : ∀ k, (∑ j, if j = k then 0 else z j) ≤ 0) : PriceBound z := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp +decide [Fin.sum_univ_four] at h0 h1 h2 h3
  refine ⟨by linarith,?_⟩
  intro i j hi hj hn
  apply or_iff_not_imp_left.mpr
  intro he
  fin_cases i <;> fin_cases j <;> first | contradiction | linarith!

def pattern (s i : Fin 4) : Bool := decide (s ≠ 0 ∧ (i = 0 ∨ i = s))

theorem pattern_even : ∀ s, Even (∑ i, (pattern s i).toNat) := by
  unfold pattern
  decide

theorem pattern_state : ∀ s, cutState (pattern s) = s := by
  unfold pattern cutState
  decide

theorem cutState_flip (x : Fin 4 → Bool) (b : Bool) :
    cutState (fun i => x i ^^ b) = cutState x := by
  cases b <;> simp [cutState]

private def permState (π : Equiv.Perm (Fin 4)) (s) := cutState (pattern s ∘ π)

private theorem permState_eq (π : Equiv.Perm (Fin 4)) (x : Fin 4 → Bool)
    (h : Even (∑ i, (x i).toNat)) : permState π (cutState x) = cutState (x ∘ π) := by
  obtain ⟨b,hb⟩ := state_flip (pattern (cutState x)) x (pattern_even _) h (pattern_state _)
  rw [permState,← cutState_flip _ b]
  exact congrArg cutState (funext fun i => hb (π i))

private theorem permState_left (π : Equiv.Perm (Fin 4)) (s) :
    permState π.symm (permState π s) = s := by
  have hh : Even (∑ i, ((pattern s ∘ π) i).toNat) := by
    rw [show (∑ i, ((pattern s ∘ π) i).toNat) = ∑ i, (pattern s i).toNat from
      Equiv.sum_comp π (fun i => (pattern s i).toNat)]
    exact pattern_even _
  exact (permState_eq π.symm (pattern s ∘ π) hh).trans (by
    simp [Function.comp_def,pattern_state])

private theorem PriceBound.permute {z : Fin 4 → ℝ} (hz : PriceBound z) (π : Equiv.Perm (Fin 4)) :
    PriceBound (z ∘ permState π) := by
  let σ : Equiv.Perm (Fin 4) :=
    ⟨permState π,permState π.symm,permState_left π,permState_left π.symm⟩
  have h0 : σ 0 = 0 := by simp [σ,permState,pattern,cutState]
  change PriceBound (z ∘ σ)
  constructor
  · have hs := Equiv.sum_comp σ z
    rw [Fin.sum_univ_four,Fin.sum_univ_four,h0] at hs
    simp only [Function.comp_apply]
    linarith only [hz.1,hs]
  · intro i j hi hj hn
    have ha : ∀ a, a ≠ 0 → σ a ≠ 0 := fun a h e => h (σ.injective (e.trans h0.symm))
    simp only [Function.comp_apply,h0]
    exact hz.2 _ _ (ha i hi) (ha j hj) (σ.injective.ne hn)


variable {E : Type} [DecidableEq E] {S : Finset E} {C : (E → Bool) → ℝ}

/-- A price on one star depends only on the state of its four edges. -/
def StarPrice (S : Finset E) (C : (E → Bool) → ℝ) : Prop :=
  ∃ e : Fin 4 → E, Function.Injective e ∧ univ.image e = S ∧
    ∃ z, PriceBound z ∧ ∀ x, C x = z (cutState (x ∘ e))

theorem StarPrice.zero (h : S.card = 4) : StarPrice S (fun _ => 0) := by
  obtain ⟨e,he,hs⟩ := number_star S h
  exact ⟨e,he,hs,fun _ => 0,by simp [PriceBound],fun _ => rfl⟩

theorem StarPrice.congr (h : StarPrice S C) {x y : E → Bool}
    (hxy : ∀ d ∈ S, x d = y d) : C x = C y := by
  obtain ⟨e,_,rfl,z,_,hz⟩ := h
  rw [hz,hz,show x ∘ e = y ∘ e from funext fun i =>
    hxy _ (mem_image_of_mem e (mem_univ i))]

theorem StarPrice.read (h : StarPrice S C) {a : Fin 4 → E} (ha : Function.Injective a)
    (hs : univ.image a = S) :
    ∃ z, PriceBound z ∧ ∀ x : E → Bool, Even (∑ d ∈ S, (x d).toNat) → C x = z (cutState (x ∘ a)) := by
  obtain ⟨e,he,hmem,z,hz,hc⟩ := h
  have hi (i) : ∃ j, a j = e i := by
    have : e i ∈ univ.image a := by rw [hs,← hmem]; exact mem_image_of_mem e (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp this
    exact ⟨j,hj⟩
  choose f hf using hi
  have hin : Function.Injective f := fun i j h =>
    he (by rw [← hf,← hf j,h])
  let π := Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr ⟨hin,rfl⟩)
  refine ⟨z ∘ permState π,hz.permute π,?_⟩
  intro x hx
  rw [← hs,sum_image ha.injOn] at hx
  rw [hc,Function.comp_apply,permState_eq π (x ∘ a) hx]
  exact congrArg (fun v => z (cutState v)) (funext fun i => congrArg x (hf i).symm)

#print axioms StarPrice.read

variable {V : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The price at the root replaces all costs on a shore.
The repair must connect each color after removal of the root. -/
def OpenPrices (g : E → Option V × Option V) : Prop :=
  ∀ w : E → ℝ, (∀ d, 0 ≤ w d) →
    ∀ C : V → (E → Bool) → ℝ, (∀ v, StarPrice (star g (some v)) (C v)) →
      ∃ P, StarPrice (star g none) P ∧ ∀ y : E → Bool,
        Even (∑ e ∈ star g none, (y e).toNat) →
        ∃ x H, Parity g x ∧ (∀ d ∈ star g none, x d = y d) ∧
          (∀ r b, Connected (interior g r) (color x b ∪ H)) ∧
          6 * (∑ d ∈ H, w d) + ∑ v, C v x ≤ (∑ d, w d) + P y

/-- The open condition on the graphs with no proper four-edge cut. -/
def AtomicPrices (n : ℕ) : Prop :=
  ∀ {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
    (G : B → Option W × Option W), 4 ≤ Fintype.card (Option W) →
    Fintype.card (Option W) ≤ n → Quartic G → (∀ e, (G e).1 ≠ (G e).2) →
    SixCuts G → OpenPrices G
end
end RailBridge.Paired
