import LocalHyperbolic
import HyperbolicMetricSharp
import QuartetBounds

namespace TourDecomposition.Quartet
open Finset TreeBalance

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- A rooted or full four-point certificate separates one orientation of a clean cut. -/
def HyperbolicSide (d : V → V → ℝ) (D A : Finset V) : Prop :=
  ∃ B : Finset V, (B = A ∨ B = Aᶜ) ∧
    ∃ r₀ : V, ∃ M δ h H : ℝ,
      0 ≤ δ ∧
      ((h + 4 * δ < H ∧
          ∀ i j k, i ∉ D → j ∉ D → k ∉ D →
            d i k + d j r₀ ≤ max (d i j + d k r₀) (d j k + d i r₀) + 2 * δ) ∨
        (h + 3 * δ < H ∧
          ∀ a b c w, a ∉ D → b ∉ D → c ∉ D → (w = r₀ ∨ w ∉ D) →
            d a c + d b w ≤ max (d a b + d c w) (d b c + d a w) + 2 * δ)) ∧
      (∀ v y, v ∈ B → y ∈ B → v ∉ D → y ∉ D → v ≠ y →
        HyperbolicGauge.gauge d r₀ M v y ≤ h) ∧
      (∀ u v, u ∉ B → v ∈ B → u ∉ D → v ∉ D →
        H ≤ HyperbolicGauge.gauge d r₀ M u v)

omit [Fintype V] in
private theorem strictOn_of_small_inside {q : V → V → ℚ} {S A : Finset V}
    (hcard : (S ∩ A).card ≤ 1) : StrictOn q S A := by
  intro u v x y _ hv _ hy _ _ hvA hyA _ hvy
  have hv' : v ∈ S ∩ A := mem_inter.mpr ⟨hv,hvA⟩
  have hy' : y ∈ S ∩ A := mem_inter.mpr ⟨hy,hyA⟩
  exact False.elim (hvy (card_le_one.mp hcard v hv' y hy'))

omit [Fintype V] in
private theorem strictOn_of_small_outside {q : V → V → ℚ} {S A : Finset V}
    (hcard : (S \ A).card ≤ 1) : StrictOn q S A := by
  intro u _ x _ hu _ hx _ huA hxA _ _ hux _
  have hu' : u ∈ S \ A := mem_sdiff.mpr ⟨hu,huA⟩
  have hx' : x ∈ S \ A := mem_sdiff.mpr ⟨hx,hxA⟩
  exact False.elim (hux (card_le_one.mp hcard u hu' x hx'))

private theorem strictOn_of_hyperbolicSide {q : V → V → ℚ}
    (hq : ∀ i j, q i j = q j i) {D A : Finset V}
    (hc : HyperbolicSide (fun i j => (q i j : ℝ)) D A) : StrictOn q Dᶜ A := by
  obtain ⟨B,hBA,r₀,M,δ,h,H,hδ,hmode,hin,hcross⟩ := hc
  let s : V → Bool := fun v => decide (v ∈ B)
  have hsTrue (v : V) : s v = true ↔ v ∈ B := by simp [s]
  have hsFalse (v : V) : s v = false ↔ v ∉ B := by simp [s]
  have hdSymm : ∀ i j, i ∉ D → j ∉ D → (q i j : ℝ) = (q j i : ℝ) := by
    intro i j _ _
    exact_mod_cast hq i j
  have hstrictB : StrictOn q Dᶜ B := by
    intro u v x y hu hv hx hy huB hxB hvB hyB hux hvy
    have huD : u ∉ D := by simpa using hu
    have hvD : v ∉ D := by simpa using hv
    have hxD : x ∉ D := by simpa using hx
    have hyD : y ∉ D := by simpa using hy
    have he : (q u x : ℝ) + q v y < q u v + q x y := by
      rcases hmode with ⟨hrootGap,hhyp⟩ | ⟨hfullGap,hfour⟩
      · exact LocalHyperbolic.hyperbolic_local_exchange
          (fun i j => (q i j : ℝ)) r₀ M δ h H D s hδ hrootGap hdSymm hhyp
          (fun a b ha hb da db hab => hin a b ((hsTrue a).mp ha) ((hsTrue b).mp hb)
            da db hab)
          (fun a b ha hb da db => hcross a b ((hsFalse a).mp ha) ((hsTrue b).mp hb)
            da db)
          ((hsFalse u).mpr huB) ((hsFalse x).mpr hxB)
          ((hsTrue v).mpr hvB) ((hsTrue y).mpr hyB)
          huD hvD hxD hyD hux hvy
      · exact HyperbolicMetricSharp.four_point_local_exchange
          (fun i j => (q i j : ℝ)) r₀ M δ h H D s hδ hfullGap hdSymm hfour
          (fun a b ha hb da db hab => hin a b ((hsTrue a).mp ha) ((hsTrue b).mp hb)
            da db hab)
          (fun a b ha hb da db => hcross a b ((hsFalse a).mp ha) ((hsTrue b).mp hb)
            da db)
          ((hsFalse u).mpr huB) ((hsFalse x).mpr hxB)
          ((hsTrue v).mpr hvB) ((hsTrue y).mpr hyB)
          huD hvD hxD hyD hux hvy
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa only [Rat.cast_add] using he
  rcases hBA with rfl | rfl
  · exact hstrictB
  · simpa using strictOn_compl hq hstrictB

/-- Rooted hyperbolic certificates give a limit for the inferred exception set. -/
theorem exceptions_card_le_of_hyperbolic_tree (q : V → V → ℚ)
    (hq : ∀ i j, q i j = q j i) (D : Finset V) (r : V) (t : BinTree V)
    (ht : t.DisjointSubtrees) (hleaves : t.leaves = univ)
    (hcert : ∀ A ∈ t.sides, 2 ≤ (Dᶜ ∩ A).card → 2 ≤ (Dᶜ \ A).card →
      HyperbolicSide (fun i j => (q i j : ℝ)) D A) :
    (exceptions q).card ≤ D.card := by
  apply (recover q hq r).2 D t ht hleaves
  intro A hA
  by_cases hin : 2 ≤ (Dᶜ ∩ A).card
  · by_cases hout : 2 ≤ (Dᶜ \ A).card
    · exact strictOn_of_hyperbolicSide hq (hcert A hA hin hout)
    · apply strictOn_of_small_outside
      omega
  · apply strictOn_of_small_inside
    omega

/-- Hyperbolic certificates give concrete inferred table and candidate bounds. -/
theorem solve_hyperbolic_counts (q : V → V → ℚ)
    (hq : ∀ i j, q i j = q j i) (D : Finset V) (r : V) (t : BinTree V)
    (ht : t.DisjointSubtrees) (hleaves : t.leaves = univ)
    (hcert : ∀ A ∈ t.sides, 2 ≤ (Dᶜ ∩ A).card → 2 ≤ (Dᶜ \ A).card →
      HyperbolicSide (fun i j => (q i j : ℝ)) D A) :
    let n := Fintype.card V
    let K := D.card
    let M := 4 * 16^K * (n+1)^2
    let E := exceptions q
    let inferred := tree q Eᶜ r
    let pass := GlobalPorts.pass fun _ => E
    (∀ s, (rankRunTable q r pass s).card ≤ M) ∧
      rankCandidateCount q r pass inferred ≤ n * (n+1)^2 + (n-1) * M^2 := by
  intro n K M E inferred pass
  have hk : E.card ≤ K := exceptions_card_le_of_hyperbolic_tree q hq D r t ht hleaves hcert
  let m := 4 * 16^E.card * (n+1)^2
  have hm : m ≤ M := by
    dsimp [m,M]
    gcongr
    norm_num
  obtain ⟨_,_,htable,hcandidate⟩ := solve_bounds q hq r
  constructor
  · intro s
    exact (htable s).trans hm
  · exact hcandidate.trans (by
      apply Nat.add_le_add_left
      gcongr)

#print axioms exceptions_card_le_of_hyperbolic_tree
#print axioms solve_hyperbolic_counts

end TourDecomposition.Quartet
