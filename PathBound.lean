import PairPaths

/-!
# Path bounds in the two cases of the induction

One set of prices must satisfy the bound for each choice of edges
and each set of vertices that can use the two pairs together.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u t : V} {e f : E} {r q : Fin 4 → E}
    {s : Fin 4} {w : E → ℝ} {C : V → (E → Bool) → ℝ} {Z : Fin 4 → ℝ}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ l : ℝ}

/-- Remove D. Each set T that rejoins the ends of all removed edges
must have sufficient price. B lists the vertices that stay intact.
The vertices of L must stay split. -/
def PathBound (P : PairCharges g u C) (m : V → Fin 3) (w : E → ℝ) (ρ : ℝ)
    (L : Finset V) (D : Finset E) (c : ℝ) : Prop :=
  ∀ B, Disjoint B L → ∀ T, Disjoint D T →
    (∀ d ∈ D ∪ T, (g d).1 ≠ u ∧ (g d).2 ≠ u) → Spans (P.split m B) T D →
    6 * ρ - 1 + c * (∑ d ∈ D, w d) ≤
      5 * c * (∑ d ∈ T, w d) + ∑ v ∈ B, max 0 (P.a v (m v))

/-- At zero price, some removed edge must have its ends on opposite
sides of a cut. Only positive marks and the required splits remain. -/
theorem PathBound.cut {P : PairCharges g u C} {m : V → Fin 3} {L : Finset V}
    {D : Finset E} {c : ℝ} (h : PathBound P m w ρ L D c)
    (hw : ∀ d, 0 ≤ w d) (hρ : 1/6 < ρ) (hc : 0 ≤ c)
    (ho : ∀ d ∈ D, (g d).1 ≠ u ∧ (g d).2 ≠ u) :
    let B := (univ.filter fun v => P.a v (m v) ≤ 0) \ L
    ∃ b : V × Bool → Bool, (∃ d ∈ D, b (P.split m B d).1 ≠ b (P.split m B d).2) ∧
      ∀ d, d ∉ D → (g d).1 ≠ u → (g d).2 ≠ u → w d = 0 →
        b (P.split m B d).1 = b (P.split m B d).2 := by
  intro B
  let T := univ.filter fun d => d ∉ D ∧ (g d).1 ≠ u ∧ (g d).2 ≠ u ∧ w d = 0
  have hh : ¬ Spans (P.split m B) T D := by
    intro hs
    have hB : Disjoint B L := disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).2
    have hT : Disjoint D T := disjoint_left.mpr fun _ hd ht => (mem_filter.mp ht).2.1 hd
    have hb := h B hB T hT (fun d hd => (mem_union.mp hd).elim (ho d) (fun h =>
      ⟨(mem_filter.mp h).2.2.1,(mem_filter.mp h).2.2.2.1⟩)) hs
    have hw' : (∑ d ∈ T, w d) = 0 := sum_eq_zero fun d hd => (mem_filter.mp hd).2.2.2.2
    have hzero : (∑ v ∈ B, max 0 (P.a v (m v))) = 0 :=
      sum_eq_zero fun v hv => max_eq_left (mem_filter.mp (mem_sdiff.mp hv).1).2
    rw [hw',hzero] at hb
    have hpos : 0 ≤ ∑ d ∈ D, w d := sum_nonneg fun _ _ => hw _
    linarith only [hb,hρ,mul_nonneg hc hpos]
  unfold Spans at hh
  push_neg at hh
  obtain ⟨b,hb,hd⟩ := hh
  exact ⟨b,hd,fun d hd h1 h2 hw => hb d (mem_filter.mpr ⟨mem_univ _,hd,h1,h2,hw⟩)⟩

variable (h : BalancedTest g u r s w (fun d => (∑ v, C v d) +
    l * (2 - 3 * diff (d e) (d f))) ρ p x H)
    (hp : RootedPrices g u) (hg : Quartic g) (hr : Function.Injective r)
    (hi : univ.image r = star g u) (he : e ∈ star g u) (ht : t ≠ u)
    (hu : C u = fun _ => 0)
include h hp hg hr hi he ht hu

theorem BalancedTest.ordinary_paths (hs : TightStars g {u} C p x) :
    ∃ (P : PairCharges g u C) (m : V → Fin 3),
      (∀ v j, j ≠ m v → P.a v j ≤ 0) ∧ PathBound P m w ρ ∅ {f} (2/3) := by
  obtain ⟨_,d,j,A,hd,hd',hj,_,hsum,hread,hn,_⟩ := hs t (by simpa)
  have hs' : TightStars g {u,t} C p x := fun v hv =>
    hs v (fun h => hv (mem_insert.mpr (.inl (mem_singleton.mp h))))
  obtain ⟨P,_,ha,hm⟩ := hs'.pair_charges hr hi ht hu hd hd' hsum hread
  have hpos (v) : ∃ m : Fin 3, ∀ j, j ≠ m → P.a v j ≤ 0 := by
    by_cases hv : v = t
    · subst v
      obtain ⟨m,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
      refine ⟨m,fun i h => ?_⟩
      rw [ha]
      exact div_nonpos_of_nonpos_of_nonneg
        (hn _ (Fin.succ_ne_zero i) ((Fin.succ_injective _).ne h)) (by norm_num)
    exact hm v hv
  choose m hm using hpos
  refine ⟨P,m,hm,?_⟩
  intro B _ T hdis ho hspan
  have hh := h.path_price P hp hg hr hi he (ho _ (by simp)) hm
    (fun d hd => ho d (mem_union_right _ hd)) (disjoint_left.mp hdis (mem_singleton_self _)) hspan
  rw [sum_singleton]
  linarith only [hh]

theorem BalancedTest.contracted_paths (hs : TightStars g {u,t} C p x)
    (hq : Function.Injective q) (hq' : univ.image q = star g t) (hf : q 1 = f)
    (hz : Z 1 + Z 2 + Z 3 = 0) (h3 : Z 0 + 2 * Z 3 ≤ 0)
    (hread : ∀ y, C t y = Z (cutState (y ∘ q))) :
    ∃ P : PairCharges g u C, P.d t = q ∧ (∀ j, P.a t j = (Z 0 + 2 * Z j.succ) / 6) ∧
      (∀ v, v ≠ t → ∃ m : Fin 3, ∀ j, j ≠ m → P.a v j ≤ 0) ∧
      ∀ m : V → Fin 3, (∀ v, v ≠ t → ∀ j, j ≠ m v → P.a v j ≤ 0) →
      ∀ b, (m t = 0 ∧ b = q 2 ∨ m t = 1 ∧ b = q 0) → PathBound P m w ρ {t} {f,b} 1 := by
  obtain ⟨P,hqP,ha,hm⟩ := hs.pair_charges hr hi ht hu hq hq' hz hread
  refine ⟨P,hqP,ha,hm,?_⟩
  intro m hm b hb B hB T hdis ho hspan
  have hne : f ≠ b := by
    rw [← hf]
    rcases hb with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact hq.ne (by decide)
  have h3' : P.a t 2 ≤ 0 := by
    rw [ha]
    exact div_nonpos_of_nonpos_of_nonneg h3 (by norm_num)
  have hh := h.two_paths P hp hg hr hi he hm (by rw [hqP,hf]) h3'
    (by rw [hqP]; exact hb) (disjoint_left.mp hB · (mem_singleton_self _))
    (by simpa using ho) (disjoint_left.mp hdis (by simp)) (disjoint_left.mp hdis (by simp)) hspan
  rw [sum_pair hne]
  linarith only [hh]

#print axioms PathBound.cut
#print axioms BalancedTest.ordinary_paths
#print axioms BalancedTest.contracted_paths

end
end RailBridge.Paired
