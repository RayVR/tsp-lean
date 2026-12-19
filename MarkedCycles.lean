import GapGraph
import GapOrder
import GapExpansion

/-!
# Active ports on disjoint cycles

Each site is a cycle with its own length.
Each cycle has four active ports, and no two inactive ports are adjacent.
`assemble_gaps` uses `gap_order` on each cycle to make `Gaps`.
Then it uses `After.protected` to show that the active rails are protected.
-/

namespace CircuitSwitch

open Finset

/-- Make `Gaps` and show `Protected` for four active ports on each cycle. -/
theorem assemble_gaps {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
    (n : I → ℕ) [∀ i, NeZero (n i)]
    (q : (Σ i, Fin (n i)) ≃ (E × Bool)) (C : Equiv.Perm (E × Bool))
    (hc : ∀ i (k : Fin (n i)), C (q ⟨i,k⟩) = q ⟨i,k+1⟩)
    (M : Finset E) (hs : Simple (fun z => (q.symm z).1))
    (ht : After (fun z => (q.symm z).1) M)
    (h4 : ∀ i, (univ.filter fun k : Fin (n i) => (q ⟨i,k⟩).1 ∉ M).card = 4)
    (hn : ∀ z : E × Bool, z.1 ∈ M → (C z).1 ∉ M) :
    ∃ r : I × Fin 4 → E × Bool, Gaps C M r ∧ Protected (Gaps.rail r) := by
  have hord : ∀ i : I, ∃ f : Fin 4 → Fin (n i),
      Function.Injective f ∧
      (∀ k, decide ((q ⟨i, k⟩).1 ∈ M) = false ↔ ∃ m, f m = k) ∧
      ∀ m, (if decide ((q ⟨i, f m + 1⟩).1 ∈ M) then f m + 1 + 1 else f m + 1) = f (m + 1) := by
    intro i
    refine gap_order (fun k : Fin (n i) => decide ((q ⟨i, k⟩).1 ∈ M)) ?_ ?_
    · simpa [decide_eq_false_iff_not] using h4 i
    · intro k hk
      rw [decide_eq_true_eq] at hk
      rw [decide_eq_false_iff_not, ← hc i k]
      exact hn (q ⟨i, k⟩) hk
  choose f hfi hfc hfn using hord
  let r : I × Fin 4 → E × Bool := fun u => q ⟨u.1, f u.1 u.2⟩
  have hr_inj : Function.Injective r := by
    rintro ⟨i, m⟩ ⟨j, l⟩ h
    have hq : (⟨i, f i m⟩ : Σ i, Fin (n i)) = ⟨j, f j l⟩ := q.injective h
    have hij : i = j := congrArg Sigma.fst hq
    subst hij
    have hf : f i m = f i l := eq_of_heq (Sigma.mk.inj hq).2
    exact Prod.ext rfl (hfi i hf)
  have hr_cover : ∀ z : E × Bool, z.1 ∉ M ↔ ∃ u, r u = z := by
    intro z
    constructor
    · intro hz
      rcases hqz : q.symm z with ⟨i, k⟩
      have hqk : q ⟨i, k⟩ = z := by rw [← hqz, q.apply_symm_apply]
      have hk : decide ((q ⟨i, k⟩).1 ∈ M) = false := by
        rw [decide_eq_false_iff_not, hqk]
        exact hz
      obtain ⟨m, hm⟩ := (hfc i k).mp hk
      exact ⟨(i, m), by simp [r, hm, hqk]⟩
    · rintro ⟨⟨i, m⟩, rfl⟩
      have hk : decide ((q ⟨i, f i m⟩).1 ∈ M) = false := (hfc i (f i m)).mpr ⟨m, rfl⟩
      exact decide_eq_false_iff_not.mp hk
  have hr_next : ∀ i k,
      (if (C (r (i, k))).1 ∈ M then C (C (r (i, k))) else C (r (i, k))) = r (i, k + 1) := by
    intro i k
    have h1 : C (r (i, k)) = q ⟨i, f i k + 1⟩ := hc i (f i k)
    rw [h1, hc i (f i k + 1)]
    have hstep := hfn i k
    by_cases hmem : (q ⟨i, f i k + 1⟩).1 ∈ M
    · rw [if_pos hmem]
      rw [decide_eq_true hmem, if_pos rfl] at hstep
      exact congrArg (fun t => q ⟨i, t⟩) hstep
    · rw [if_neg hmem]
      rw [decide_eq_false hmem, if_neg Bool.false_ne_true] at hstep
      exact congrArg (fun t => q ⟨i, t⟩) hstep
  have hg : Gaps C M r := ⟨hr_inj, hr_cover, hn, hr_next⟩
  have hsite : ∀ i k, (q.symm (r (i, k))).1 = i := by
    intro i k
    simp [r]
  exact ⟨r, hg, After.protected hr_inj hr_cover hs ht hsite⟩

#print axioms assemble_gaps

end CircuitSwitch

/-!
## Mixtures of squares, pentagons and hexagons

The active degree is four at each site. The number of marked rails can differ.
Each site has its own length and cyclic order.
-/

namespace CircuitSwitch

open Finset RailBridge RailBridge.Subdivision RailMixture FractionalCuts
open TourCertificate TSPRealTours

variable {I E W J : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W] [Fintype J]

omit [Fintype I] [Nonempty I] [DecidableEq I] [Fintype E] in
private theorem no_fixed_port {C : Equiv.Perm (E × Bool)} {M : Finset E}
    {a : I × Fin 4 → E × Bool} (h : Gaps C M a) (z : E × Bool) : C z ≠ z := by
  intro hz
  have hn : z.1 ∉ M := fun hm => h.apart _ hm (by rwa [hz])
  obtain ⟨⟨i,k⟩,rfl⟩ := (h.cover z).mp hn
  have he := h.next i k
  rw [hz,if_neg hn] at he
  exact (show ∀ x : Fin 4, x ≠ x+1 by decide) k (congrArg Prod.snd (h.inj he))

/-- A law on sets of rails gives a single list of tours for all metrics. -/
theorem marked_cycle_expansion (n : I → ℕ) [∀ i, NeZero (n i)]
    (q : (Σ i, Fin (n i)) ≃ (E × Bool)) (C : Equiv.Perm (E × Bool))
    (hc : ∀ i (k : Fin (n i)), C (q ⟨i,k⟩) = q ⟨i,k+1⟩)
    (hs : Simple (fun z => (q.symm z).1))
    (M : J → Finset E) (ht : ∀ j, After (fun z => (q.symm z).1) (M j))
    (h4 : ∀ j i, (univ.filter fun k : Fin (n i) => (q ⟨i,k⟩).1 ∉ M j).card = 4)
    (ha : ∀ j (z : E × Bool), z.1 ∈ M j → (C z).1 ∉ M j)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1)
    (hm : ∀ e, 3 * (∑ j, if e ∈ M j then p j else 0) ≤ 1)
    (r : W) (L : E → List W) (hall : ∀ e, (L e).Nodup)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (hcard : 3 ≤ Fintype.card W) :
    ∃ x : W → W → ℝ, SubtourFeasible x ∧
      (∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L C c / 2) ∧
      ∃ t : ℕ, 0 < t ∧ EqualTours r x t ∧ ∃ F : Fin (3*t) → W → W → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * t * x u v := by
  have hg := fun j => assemble_gaps n q C hc (M j) hs (ht j) (h4 j) (ha j)
  obtain ⟨j,_⟩ := choose_marks M p hp h1 hm (fun _ => 0) (fun _ => le_rfl)
  obtain ⟨_,h,_⟩ := hg j
  refine gap_expansion C M hg p hp h1 hm ?_ r L hall hdisj hcover hL hcard
  intro z he
  have hs' : (q.symm (C z)).1 = (q.symm z).1 := by
    obtain ⟨⟨i,k⟩,rfl⟩ := q.surjective z
    rw [hc,q.symm_apply_apply,q.symm_apply_apply]
  rcases z with ⟨e,b⟩
  rcases hC : C (e,b) with ⟨f,d⟩
  rw [hC] at hs' he
  change e = f at he
  subst f
  have hn : d ≠ b := fun hd => no_fixed_port h (e,b) (hC.trans (by rw [hd]))
  cases b <;> cases d <;> simp at hn
  · exact hs.no_loop e hs'.symm
  exact hs.no_loop e hs'

#print axioms marked_cycle_expansion

end CircuitSwitch
