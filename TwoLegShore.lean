import LegStates
import LegTotals
import PathLawGlue

/-!
# Exact state law for a two-leg shore

A subtour point has tight suffix cuts on two linear arms `A` and `B` and a tight cut on their union `A ⊕ B`.
The cross weight between the two arms is equal to `1`.
Each arm gives a convex combination of permutations on `Option A` or `Option B` with one outer endpoint and one sibling endpoint.
A coupling of the two mixtures at the sibling endpoints adds one bridge edge.
This coupling gives an exact connected parity state law on `A ⊕ B`.
-/

namespace TightChain

open Finset
open scoped BigOperators

noncomputable section

/-- Show that the full arm image has cut weight `2` when each suffix cut has weight `2`. -/
lemma cutWeight_image_of_tight_suffix {W V : Type}
    [Fintype W] [LinearOrder W] [OrderTop W] [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (q : W → V)
    (ht : ∀ w : W, FractionalCuts.cutWeight x ((Finset.univ.filter fun t : W => w ≤ t).image q) = 2) :
    FractionalCuts.cutWeight x (Finset.univ.image q) = 2 := by
  let m : W := Finset.univ.min' ⟨⊤, Finset.mem_univ ⊤⟩
  have hfilt : (Finset.univ.filter fun t : W => m ≤ t) = Finset.univ := by
    ext t
    simp [m, Finset.min'_le]
  simpa [hfilt] using ht m

/-- Show that the total bridge weight between two tight arms in a tight union is equal to `1`. -/
theorem two_leg_bridge_weight {A B V : Type}
    [Fintype A] [LinearOrder A] [OrderTop A]
    [Fintype B] [LinearOrder B] [OrderTop B]
    [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (p : A ⊕ B → V) (hp : Function.Injective p)
    (htA : ∀ a : A, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : A => a ≤ t).image (fun t => p (Sum.inl t))) = 2)
    (htB : ∀ b : B, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : B => b ≤ t).image (fun t => p (Sum.inr t))) = 2)
    (htU : FractionalCuts.cutWeight x (Finset.univ.image p) = 2) :
    (∑ a : A, ∑ b : B, x (p (Sum.inl a)) (p (Sum.inr b))) = 1 := by
  let SA : Finset V := Finset.univ.image (fun a : A => p (Sum.inl a))
  let SB : Finset V := Finset.univ.image (fun b : B => p (Sum.inr b))
  have hunion : Finset.univ.image p = SA ∪ SB := by
    ext v
    simp only [SA, SB, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      cases u with
      | inl a => exact Or.inl ⟨a, rfl⟩
      | inr b => exact Or.inr ⟨b, rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr b, rfl⟩
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rcases mem_image.mp hvA with ⟨a, _, rfl⟩
    rcases mem_image.mp hvB with ⟨b, _, hb⟩
    have hsum : Sum.inr b = Sum.inl a := hp hb
    cases hsum
  have hcutA : FractionalCuts.cutWeight x SA = 2 :=
    cutWeight_image_of_tight_suffix (fun a : A => p (Sum.inl a)) htA
  have hcutB : FractionalCuts.cutWeight x SB = 2 :=
    cutWeight_image_of_tight_suffix (fun b : B => p (Sum.inr b)) htB
  have hpos := cutWeight_union_of_disjoint hx.symm hdisj
  have hcross :
      FractionalCuts.crossWeight x SA SB =
        ∑ a : A, ∑ b : B, x (p (Sum.inl a)) (p (Sum.inr b)) := by
    unfold FractionalCuts.crossWeight
    rw [sum_image (fun _ _ _ _ h => Sum.inl.inj (hp h))]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_image (fun _ _ _ _ h => Sum.inr.inj (hp h))]
  rw [← hunion, htU, hcutA, hcutB, hcross] at hpos
  linarith

/-- Give a permutation law on one tight arm with exact marginals and exact internal cost. -/
private lemma single_leg_law {W V : Type}
    [Fintype W] [LinearOrder W] [OrderTop W] [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (q : W → V) (hq : Function.Injective q)
    (ht : ∀ w : W, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W => w ≤ t).image q) = 2)
    (l r : W → ℝ) (hl : ∀ w, 0 ≤ l w) (hr : ∀ w, 0 ≤ r w)
    (hl1 : ∑ w, l w = 1) (hr1 : ∑ w, r w = 1)
    (hext : ∀ v, l v + r v + (∑ u, x (q v) (q u)) = 2) :
    ∃ ν : Equiv.Perm (Option W) → ℝ,
      (∀ σ, 0 ≤ ν σ) ∧ (∑ σ, ν σ = 1) ∧
      (∀ σ, 0 < ν σ → ∀ u : W, u ≠ ⊤ → u < (σ (some u)).getD ⊤) ∧
      (∀ v, (∑ σ, if (σ none).getD ⊤ = v then ν σ else 0) = l v) ∧
      (∀ v, (∑ σ, if (σ (some ⊤)).getD ⊤ = v then ν σ else 0) = r v) ∧
      (∀ c : W → W → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∑ σ, ν σ * (∑ u, c u (legStep σ u))) =
          FractionalCuts.objective c (fun u v => x (q u) (q v))) := by
  obtain ⟨μ, hμ0, hμ1, hμinc, hμl, _, hμcost, hμK⟩ :=
    leg_states (Y := Unit) hx q hq ht l r hl hr hl1 hr1 hext
      (fun u _ => r u) (fun u _ => hr u) (fun u => by simp)
  let ν : Equiv.Perm (Option W) → ℝ := fun σ => μ (σ, ())
  refine ⟨ν, fun σ => hμ0 (σ, ()), ?_, fun σ hσ => hμinc (σ, ()) hσ, ?_, ?_, ?_⟩
  · simpa [ν, Fintype.sum_prod_type, Fintype.sum_unique] using hμ1
  · intro v
    simpa [ν, Fintype.sum_prod_type, Fintype.sum_unique] using hμl v
  · intro v
    have hKv := hμK (fun u _ => if u = v then (1 : ℝ) else 0)
    simpa [ν, Fintype.sum_prod_type, Fintype.sum_unique] using hKv
  · intro c hcsym hc0
    simpa [ν, FractionalCuts.objective, Fintype.sum_prod_type, Fintype.sum_unique] using
      hμcost c hcsym hc0

/-- Give an exact connected parity state law on a tight two-leg shore `A ⊕ B`.
The outer endpoint marginal is equal to the cut weight out of `Finset.univ.image p`.
The expected internal cost is equal to the Held-Karp objective for each symmetric
zero-diagonal cost `c` on `A ⊕ B`. -/
theorem two_leg_shore_law {A B V : Type}
    [Fintype A] [LinearOrder A] [OrderTop A]
    [Fintype B] [LinearOrder B] [OrderTop B]
    [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (p : A ⊕ B → V) (hp : Function.Injective p)
    (htA : ∀ a : A, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : A => a ≤ t).image (fun t => p (Sum.inl t))) = 2)
    (htB : ∀ b : B, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : B => b ≤ t).image (fun t => p (Sum.inr t))) = 2)
    (htU : FractionalCuts.cutWeight x (Finset.univ.image p) = 2) :
    ∃ (I : Type) (_ : Fintype I) (μ : I → ℝ)
      (g : I → (A ⊕ B ⊕ Unit) → (A ⊕ B) × (A ⊕ B)) (a b : I → A ⊕ B),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i = 1) ∧
      (∀ i, 0 < μ i → ∀ f : A ⊕ B → ZMod 2,
        (∑ e, (f (g i e).1 + f (g i e).2)) = f (a i) + f (b i)) ∧
      (∀ i, 0 < μ i → ∀ f : A ⊕ B → Bool,
        (∀ e, f (g i e).1 = f (g i e).2) → ∀ u v, f u = f v) ∧
      (∀ u : A ⊕ B,
        RailBridge.expectedEndpoint μ a b u = ∑ v ∈ (Finset.univ.image p)ᶜ, x (p u) v) ∧
      (∀ c : (A ⊕ B) → (A ⊕ B) → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∑ i, μ i * ∑ e, c (g i e).1 (g i e).2) =
          FractionalCuts.objective c (fun u v => x (p u) (p v))) := by
  classical
  let SA : Finset V := Finset.univ.image (fun a : A => p (Sum.inl a))
  let SB : Finset V := Finset.univ.image (fun b : B => p (Sum.inr b))
  let SU : Finset V := Finset.univ.image p
  have hunion : SU = SA ∪ SB := by
    ext v
    simp only [SU, SA, SB, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      cases u with
      | inl a => exact Or.inl ⟨a, rfl⟩
      | inr b => exact Or.inr ⟨b, rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr b, rfl⟩
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rcases mem_image.mp hvA with ⟨a, _, rfl⟩
    rcases mem_image.mp hvB with ⟨b, _, hb⟩
    have hsum : Sum.inr b = Sum.inl a := hp hb
    cases hsum
  have hpA : Function.Injective (fun a : A => p (Sum.inl a)) :=
    fun _ _ h => Sum.inl.inj (hp h)
  have hpB : Function.Injective (fun b : B => p (Sum.inr b)) :=
    fun _ _ h => Sum.inr.inj (hp h)
  let lA : A → ℝ := fun a => ∑ v ∈ SUᶜ, x (p (Sum.inl a)) v
  let rA : A → ℝ := fun a => ∑ b : B, x (p (Sum.inl a)) (p (Sum.inr b))
  let lB : B → ℝ := fun b => ∑ v ∈ SUᶜ, x (p (Sum.inr b)) v
  let rB : B → ℝ := fun b => ∑ a : A, x (p (Sum.inl a)) (p (Sum.inr b))
  have hlA0 : ∀ a, 0 ≤ lA a := fun a => sum_nonneg fun v _ => hx.nonneg _ _
  have hrA0 : ∀ a, 0 ≤ rA a := fun a => sum_nonneg fun b _ => hx.nonneg _ _
  have hlB0 : ∀ b, 0 ≤ lB b := fun b => sum_nonneg fun v _ => hx.nonneg _ _
  have hrB0 : ∀ b, 0 ≤ rB b := fun b => sum_nonneg fun a _ => hx.nonneg _ _
  have hbridge : (∑ a : A, ∑ b : B, x (p (Sum.inl a)) (p (Sum.inr b))) = 1 :=
    two_leg_bridge_weight hx p hp htA htB htU
  have hrA1 : ∑ a : A, rA a = 1 := hbridge
  have hrB1 : ∑ b : B, rB b = 1 := by
    simpa [rB] using (sum_comm.trans hbridge)
  have hextA : ∀ a : A, lA a + rA a + (∑ a' : A, x (p (Sum.inl a)) (p (Sum.inl a'))) = 2 := by
    intro a
    have hrow : (∑ v ∈ SU, x (p (Sum.inl a)) v) + (∑ v ∈ SUᶜ, x (p (Sum.inl a)) v) = 2 := by
      rw [sum_add_sum_compl, hx.row_sum]
    have hSU :
        (∑ v ∈ SU, x (p (Sum.inl a)) v) =
          (∑ a' : A, x (p (Sum.inl a)) (p (Sum.inl a'))) + rA a := by
      rw [hunion, sum_union hdisj]
      congr 1
      · exact sum_image (fun _ _ _ _ h => hpA h)
      · exact sum_image (fun _ _ _ _ h => hpB h)
    dsimp only [lA]
    linarith
  have hextB : ∀ b : B, lB b + rB b + (∑ b' : B, x (p (Sum.inr b)) (p (Sum.inr b'))) = 2 := by
    intro b
    have hrow : (∑ v ∈ SU, x (p (Sum.inr b)) v) + (∑ v ∈ SUᶜ, x (p (Sum.inr b)) v) = 2 := by
      rw [sum_add_sum_compl, hx.row_sum]
    have hSU :
        (∑ v ∈ SU, x (p (Sum.inr b)) v) =
          rB b + (∑ b' : B, x (p (Sum.inr b)) (p (Sum.inr b'))) := by
      rw [hunion, sum_union hdisj]
      congr 1
      · rw [sum_image (fun _ _ _ _ h => hpA h)]
        exact sum_congr rfl fun a _ => hx.symm (p (Sum.inr b)) (p (Sum.inl a))
      · exact sum_image (fun _ _ _ _ h => hpB h)
    dsimp only [lB]
    linarith
  have hcutA : FractionalCuts.cutWeight x SA = 2 :=
    cutWeight_image_of_tight_suffix (fun a : A => p (Sum.inl a)) htA
  have hcutB : FractionalCuts.cutWeight x SB = 2 :=
    cutWeight_image_of_tight_suffix (fun b : B => p (Sum.inr b)) htB
  have hlA1 : ∑ a : A, lA a = 1 := by
    have hcut_eq : FractionalCuts.cutWeight x SA = (∑ a : A, lA a) + (∑ a : A, rA a) := by
      unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
      rw [sum_image (fun _ _ _ _ h => hpA h), ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      have hsplit : (∑ v ∈ SA, x (p (Sum.inl a)) v) + (∑ v ∈ SAᶜ, x (p (Sum.inl a)) v) = 2 := by
        rw [sum_add_sum_compl, hx.row_sum]
      have hinner : (∑ v ∈ SA, x (p (Sum.inl a)) v) =
          ∑ a' : A, x (p (Sum.inl a)) (p (Sum.inl a')) :=
        sum_image (fun _ _ _ _ h => hpA h)
      linarith [hextA a]
    linarith [hcutA, hcut_eq, hrA1]
  have hlB1 : ∑ b : B, lB b = 1 := by
    have hcut_eq : FractionalCuts.cutWeight x SB = (∑ b : B, lB b) + (∑ b : B, rB b) := by
      unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
      rw [sum_image (fun _ _ _ _ h => hpB h), ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      have hsplit : (∑ v ∈ SB, x (p (Sum.inr b)) v) + (∑ v ∈ SBᶜ, x (p (Sum.inr b)) v) = 2 := by
        rw [sum_add_sum_compl, hx.row_sum]
      have hinner : (∑ v ∈ SB, x (p (Sum.inr b)) v) =
          ∑ b' : B, x (p (Sum.inr b)) (p (Sum.inr b')) :=
        sum_image (fun _ _ _ _ h => hpB h)
      linarith [hextB b]
    linarith [hcutB, hcut_eq, hrB1]
  obtain ⟨νA, hνA0, hνA1, hνAinc, hνAl, hνAr, hνAcost⟩ :=
    single_leg_law hx (fun a : A => p (Sum.inl a)) hpA htA lA rA hlA0 hrA0 hlA1 hrA1 hextA
  obtain ⟨νB, hνB0, hνB1, hνBinc, hνBl, hνBr, hνBcost⟩ :=
    single_leg_law hx (fun b : B => p (Sum.inr b)) hpB htB lB rB hlB0 hrB0 hlB1 hrB1 hextB
  let uA : Equiv.Perm (Option A) → A := fun σ => (σ (some ⊤)).getD ⊤
  let uB : Equiv.Perm (Option B) → B := fun τ => (τ (some ⊤)).getD ⊤
  let D : A → B → ℝ := fun a b => x (p (Sum.inl a)) (p (Sum.inr b))
  obtain ⟨w, hw0, hwrow, hwcol, hwblock⟩ :=
    OddMatching.coupling νA νB uA uB D hνA0 hνB0 (fun a b => hx.nonneg _ _)
      (fun a => (hνAr a).symm) (fun b => (hνBr b).symm)
  let I : Type := Equiv.Perm (Option A) × Equiv.Perm (Option B)
  let μ : I → ℝ := fun i => w i.1 i.2
  let g : I → (A ⊕ B ⊕ Unit) → (A ⊕ B) × (A ⊕ B) := fun i e =>
    match e with
    | .inl a => (Sum.inl a, Sum.inl (legStep i.1 a))
    | .inr (.inl b) => (Sum.inr b, Sum.inr (legStep i.2 b))
    | .inr (.inr ()) => (Sum.inl (uA i.1), Sum.inr (uB i.2))
  let aEnd : I → A ⊕ B := fun i => Sum.inl ((i.1 none).getD ⊤)
  let bEnd : I → A ⊕ B := fun i => Sum.inr ((i.2 none).getD ⊤)
  refine ⟨I, inferInstance, μ, g, aEnd, bEnd, fun i => hw0 i.1 i.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [μ, hwrow]
    exact hνA1
  · intro i _ f
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, g, aEnd, bEnd]
    rw [leg_parity i.1 (fun a => f (Sum.inl a)), leg_parity i.2 (fun b => f (Sum.inr b))]
    have htwo : (2 : ZMod 2) = 0 := rfl
    calc
      (f (Sum.inl ((i.1 none).getD ⊤)) + f (Sum.inl (uA i.1))) +
          ((f (Sum.inr ((i.2 none).getD ⊤)) + f (Sum.inr (uB i.2))) +
            (f (Sum.inl (uA i.1)) + f (Sum.inr (uB i.2))))
          = f (Sum.inl ((i.1 none).getD ⊤)) + f (Sum.inr ((i.2 none).getD ⊤)) +
              2 * (f (Sum.inl (uA i.1)) + f (Sum.inr (uB i.2))) := by
            ring
      _ = f (Sum.inl ((i.1 none).getD ⊤)) + f (Sum.inr ((i.2 none).getD ⊤)) := by
            rw [htwo, zero_mul, add_zero]
  · intro i hi f hf
    have hνApos : 0 < νA i.1 := by
      rw [← hwrow i.1]
      exact lt_of_lt_of_le hi (single_le_sum (fun τ _ => hw0 i.1 τ) (mem_univ i.2))
    have hνBpos : 0 < νB i.2 := by
      rw [← hwcol i.2]
      exact lt_of_lt_of_le hi (single_le_sum (fun σ _ => hw0 σ i.2) (mem_univ i.1))
    have hA : ∀ a₁ a₂ : A, f (Sum.inl a₁) = f (Sum.inl a₂) :=
      leg_connected i.1 (hνAinc i.1 hνApos) (fun a => f (Sum.inl a))
        fun a => hf (.inl a)
    have hB : ∀ b₁ b₂ : B, f (Sum.inr b₁) = f (Sum.inr b₂) :=
      leg_connected i.2 (hνBinc i.2 hνBpos) (fun b => f (Sum.inr b))
        fun b => hf (.inr (.inl b))
    have hbr : f (Sum.inl (uA i.1)) = f (Sum.inr (uB i.2)) := hf (.inr (.inr ()))
    have hall : ∀ z : A ⊕ B, f z = f (Sum.inl (uA i.1)) := by
      intro z
      cases z with
      | inl a => exact hA a (uA i.1)
      | inr b => exact (hB b (uB i.2)).trans hbr.symm
    intro x₁ x₂
    exact (hall x₁).trans (hall x₂).symm
  · intro u
    unfold RailBridge.expectedEndpoint RailBridge.endpointCount
    cases u with
    | inl a =>
      rw [Fintype.sum_prod_type]
      have hterm (σ : Equiv.Perm (Option A)) (τ : Equiv.Perm (Option B)) :
          μ (σ, τ) * ((if aEnd (σ, τ) = Sum.inl a then (1 : ℝ) else 0) +
            (if bEnd (σ, τ) = Sum.inl a then 1 else 0)) =
            if (σ none).getD ⊤ = a then w σ τ else 0 := by
        simp only [μ, aEnd, bEnd, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero]
        split_ifs <;> ring
      simp_rw [hterm]
      have hinner (σ : Equiv.Perm (Option A)) :
          (∑ τ : Equiv.Perm (Option B), if (σ none).getD ⊤ = a then w σ τ else 0) =
            if (σ none).getD ⊤ = a then νA σ else 0 := by
        split_ifs
        · exact hwrow σ
        · simp
      simp_rw [hinner]
      exact hνAl a
    | inr b =>
      rw [Fintype.sum_prod_type, sum_comm]
      have hterm (τ : Equiv.Perm (Option B)) (σ : Equiv.Perm (Option A)) :
          μ (σ, τ) * ((if aEnd (σ, τ) = Sum.inr b then (1 : ℝ) else 0) +
            (if bEnd (σ, τ) = Sum.inr b then 1 else 0)) =
            if (τ none).getD ⊤ = b then w σ τ else 0 := by
        simp only [μ, aEnd, bEnd, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add]
        split_ifs <;> ring
      simp_rw [hterm]
      have hinner (τ : Equiv.Perm (Option B)) :
          (∑ σ : Equiv.Perm (Option A), if (τ none).getD ⊤ = b then w σ τ else 0) =
            if (τ none).getD ⊤ = b then νB τ else 0 := by
        split_ifs
        · exact hwcol τ
        · simp
      simp_rw [hinner]
      exact hνBl b
  · intro c hc hc0
    have hsplit :
        (∑ i : I, μ i * ∑ e : A ⊕ B ⊕ Unit, c (g i e).1 (g i e).2) =
          (∑ i : I, μ i * ∑ a : A, c (Sum.inl a) (Sum.inl (legStep i.1 a))) +
          (∑ i : I, μ i * ∑ b : B, c (Sum.inr b) (Sum.inr (legStep i.2 b))) +
          (∑ i : I, μ i * c (Sum.inl (uA i.1)) (Sum.inr (uB i.2))) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, g, mul_add, sum_add_distrib]
      ring
    have hcostA :
        (∑ i : I, μ i * ∑ a : A, c (Sum.inl a) (Sum.inl (legStep i.1 a))) =
          FractionalCuts.objective (fun a₁ a₂ => c (Sum.inl a₁) (Sum.inl a₂))
            (fun a₁ a₂ => x (p (Sum.inl a₁)) (p (Sum.inl a₂))) := by
      rw [Fintype.sum_prod_type]
      calc
        (∑ σ : Equiv.Perm (Option A), ∑ τ : Equiv.Perm (Option B),
            w σ τ * ∑ a : A, c (Sum.inl a) (Sum.inl (legStep σ a)))
            = ∑ σ : Equiv.Perm (Option A),
                νA σ * ∑ a : A, c (Sum.inl a) (Sum.inl (legStep σ a)) := by
              refine sum_congr rfl fun σ _ => ?_
              rw [← sum_mul, hwrow σ]
        _ = FractionalCuts.objective (fun a₁ a₂ => c (Sum.inl a₁) (Sum.inl a₂))
              (fun a₁ a₂ => x (p (Sum.inl a₁)) (p (Sum.inl a₂))) :=
              hνAcost (fun a₁ a₂ => c (Sum.inl a₁) (Sum.inl a₂))
                (fun a₁ a₂ => hc (Sum.inl a₁) (Sum.inl a₂))
                (fun a => hc0 (Sum.inl a))
    have hcostB :
        (∑ i : I, μ i * ∑ b : B, c (Sum.inr b) (Sum.inr (legStep i.2 b))) =
          FractionalCuts.objective (fun b₁ b₂ => c (Sum.inr b₁) (Sum.inr b₂))
            (fun b₁ b₂ => x (p (Sum.inr b₁)) (p (Sum.inr b₂))) := by
      rw [Fintype.sum_prod_type, sum_comm]
      calc
        (∑ τ : Equiv.Perm (Option B), ∑ σ : Equiv.Perm (Option A),
            w σ τ * ∑ b : B, c (Sum.inr b) (Sum.inr (legStep τ b)))
            = ∑ τ : Equiv.Perm (Option B),
                νB τ * ∑ b : B, c (Sum.inr b) (Sum.inr (legStep τ b)) := by
              refine sum_congr rfl fun τ _ => ?_
              rw [← sum_mul, hwcol τ]
        _ = FractionalCuts.objective (fun b₁ b₂ => c (Sum.inr b₁) (Sum.inr b₂))
              (fun b₁ b₂ => x (p (Sum.inr b₁)) (p (Sum.inr b₂))) :=
              hνBcost (fun b₁ b₂ => c (Sum.inr b₁) (Sum.inr b₂))
                (fun b₁ b₂ => hc (Sum.inr b₁) (Sum.inr b₂))
                (fun b => hc0 (Sum.inr b))
    have hcostBr :
        (∑ i : I, μ i * c (Sum.inl (uA i.1)) (Sum.inr (uB i.2))) =
          ∑ a : A, ∑ b : B, c (Sum.inl a) (Sum.inr b) * x (p (Sum.inl a)) (p (Sum.inr b)) := by
      rw [Fintype.sum_prod_type]
      calc
        (∑ σ : Equiv.Perm (Option A), ∑ τ : Equiv.Perm (Option B),
            w σ τ * c (Sum.inl (uA σ)) (Sum.inr (uB τ)))
            = ∑ a : A, ∑ σ ∈ univ.filter (fun σ => uA σ = a),
                ∑ τ : Equiv.Perm (Option B), w σ τ * c (Sum.inl (uA σ)) (Sum.inr (uB τ)) := by
              rw [sum_fiberwise (univ : Finset (Equiv.Perm (Option A))) uA]
        _ = ∑ a : A, ∑ σ ∈ univ.filter (fun σ => uA σ = a),
              ∑ b : B, ∑ τ ∈ univ.filter (fun τ => uB τ = b),
                w σ τ * c (Sum.inl a) (Sum.inr b) := by
              refine sum_congr rfl fun a _ => sum_congr rfl fun σ hσ => ?_
              rw [← sum_fiberwise (univ : Finset (Equiv.Perm (Option B))) uB]
              refine sum_congr rfl fun b _ => sum_congr rfl fun τ hτ => ?_
              rw [(mem_filter.mp hσ).2, (mem_filter.mp hτ).2]
        _ = ∑ a : A, ∑ b : B,
              (∑ σ ∈ univ.filter (fun σ => uA σ = a),
                ∑ τ ∈ univ.filter (fun τ => uB τ = b), w σ τ) * c (Sum.inl a) (Sum.inr b) := by
              refine sum_congr rfl fun a _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun b _ => ?_
              simp_rw [← sum_mul]
        _ = ∑ a : A, ∑ b : B, D a b * c (Sum.inl a) (Sum.inr b) := by
              refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
              congr 1
              rw [← hwblock a b]
              simp only [sum_filter]
              refine sum_congr rfl fun σ _ => ?_
              by_cases hσ : uA σ = a <;> simp [hσ]
        _ = ∑ a : A, ∑ b : B, c (Sum.inl a) (Sum.inr b) * x (p (Sum.inl a)) (p (Sum.inr b)) := by
              refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [hsplit, hcostA, hcostB, hcostBr,
      RailBridge.objective_sum hc (fun u v => hx.symm (p u) (p v))]

#print axioms two_leg_bridge_weight
#print axioms two_leg_shore_law

end

end TightChain
