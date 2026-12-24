import CriticalComparison

/-!
# Two cut conditions for the same comparison prices

At the optimum, every nonempty level has critical fraction above
one third. A different distribution, with separation two thirds,
has a level with critical fraction above five twelfths.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u t : V} {w : E → ℝ}
    {r : Fin 4 → E} {k s : Fin 4} {f : E} {C : V → (E → Bool) → ℝ}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ γ : ℝ}

omit [Fintype V] in
theorem BalancedTest.relabel_root {c : (E → Bool) → ℝ}
    (h : BalancedTest g u r s w c ρ p x H) :
    BalancedTest (rootGraph u g) none r s w c ρ p x H := by
  have ht (j y F) : testRows (rootGraph u g) none r s j y F ↔ testRows g u r s j y F := by
    simp only [testRows,rootGraph_parity,rootGraph_away]
  refine ⟨h.high,h.prices,h.mass,fun i => rootGraph_parity.mpr (h.even i),
    fun i b => rootGraph_away.mpr (h.away i b),fun j y F hy => h.lower j y F ((ht _ _ _).mp hy),
    ?_,h.charge,h.bound,h.paid,?_⟩
  · intro fee
    obtain ⟨j,y,F,hy,hc⟩ := h.select fee
    exact ⟨j,y,F,(ht _ _ _).mpr hy,hc⟩
  intro i hi
  obtain ⟨j,hj,hmin⟩ := h.optimal i hi
  exact ⟨j,hj,fun y F hy hF =>
    hmin y F (rootGraph_parity.mp hy) (fun b => rootGraph_away.mp (hF b))⟩

omit [Fintype V] in
theorem TightStars.marked {T : Finset V} (ht : TightStars g T C p x) (v : V) (hv : v ∉ T) :
    ∃ d ∈ star g v, ∃ e ∈ star g v, 2/3 ≤ sep p x d e := by
  obtain ⟨_,a,m,_,_,ha,_,_,_,_,_,he,_⟩ := ht v hv
  rw [← ha]
  exact ⟨_,mem_image_of_mem a (mem_univ 0),_,mem_image_of_mem a (mem_univ m),he.ge⟩

/-- Necessary conditions at two distributions with the same root test.
The set of thresholds uses one price vector. -/
def CriticalLevels (g : E → V × V) (u : V) (r : Fin 4 → E) (k s : Fin 4) (f : E)
    (w : E → ℝ) (C : V → (E → Bool) → ℝ) (ρ : ℝ) (p : I → ℝ) (x : I → E → Bool) : Prop :=
  ∀ o : Rest u, let G := interior (rootGraph u g) o
    (∀ (l : ℝ) (P : Finset E), 0 ≤ l → (∀ e, e ∈ P ↔ l < w e) → P.Nonempty →
      (3 * ρ - 1/6) * P.card < ∑ i, p i * (criticalEdges G (x i) P).card) ∧
    ∃ (J : Type) (_ : Fintype J) (q : J → ℝ) (y : J → E → Bool), q ∈ stdSimplex ℝ J ∧
      (∀ j, Parity g (y j)) ∧ RootMass s q (fun j => cutState (y j ∘ r)) ∧
      sep q y (r k) f = 2/3 ∧ (∑ j, q j * ∑ v, C v (y j)) ≤ 0 ∧
      ∃ (l : ℝ) (P : Finset E), 0 ≤ l ∧ (∀ e, e ∈ P ↔ l < w e) ∧ P.Nonempty ∧
        (3 * ρ - 1/12 - (∑ j, q j * ∑ v, C v (y j))/2) * P.card + 1/12 <
          ∑ j, q j * (criticalEdges G (y j) P).card

theorem BalancedTest.critical_levels
    (h : BalancedTest g u r s w
      (fun y => (∑ v, C v y) + γ * (2 - 3 * diff (y (r k)) (y f))) ρ p x H)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hi : Function.Injective r) (hr : univ.image r = star g u)
    (ht : t ≠ u) (he : r k ≠ f) (hf : f ∈ star g t)
    (hC : ∀ v, v ≠ t → StarPrice (star g v) (C v))
    (hc : ∃ a : Fin 4 → E, Function.Injective a ∧ univ.image a = star g t ∧
      ∃ z : Fin 4 → ℝ, z 1 + z 2 + z 3 ≤ 0 ∧ ∀ y, C t y = z (cutState (y ∘ a)))
    (h0 : C u = fun _ => 0)
    (hs : ∀ v, v ≠ u → ∃ d ∈ star g v, ∃ e ∈ star g v, 2/3 ≤ sep p x d e) :
    CriticalLevels g u r k s f w C ρ p x := by
  let a := Equiv.optionSubtypeNe u
  let F := rootGraph u g
  have hF := root_quartic u hg
  have h₆ := root_six u h6
  have h₄ : 4 ≤ Fintype.card (Option (Rest u)) := by rwa [Fintype.card_congr a]
  have hp : Ports F r := ⟨hi,by simp [F,live_root_star,hr]⟩
  have hne : a.symm t ≠ none := by rw [Ne,a.symm_apply_eq]; simpa [a]
  have hc' (v) (hv : v ≠ a.symm t) : StarPrice (star F v) ((C ∘ a) v) := by
    rw [live_root_star]
    exact hC (a v) (fun heq => hv (a.eq_symm_apply.mpr heq))
  have hstar : star F (a.symm t) = star g t := by rw [live_root_star,a.apply_symm_apply]
  intro o
  refine ⟨fun _ _ hl hp hn => h.relabel_root.level_critical hF h₆ h₄ o ?_ hl hp hn,?_⟩
  · intro v
    rw [live_root_star]
    exact hs v.val v.property
  obtain ⟨J,hJ,q,y,hq,hy,hm,hsep,hprice,hmono⟩ :=
    comparison_alternative hF (fun d => a.symm.injective.ne (hl d)) h₆ h₄ hp k s o
      (.inr ⟨hne,he,hstar.symm ▸ hf⟩) hc'
      (by intro _; rw [hstar]; simpa only [Function.comp_apply,a.apply_symm_apply] using hc)
      (by simpa [a])
  have hcst : (∑ j, q j * ∑ v, C v (y j)) ≤ 0 := by
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) hprice
    rw [← Equiv.sum_comp a (fun v => C v (y j))]
    rfl
  refine ⟨J,hJ,q,y,hq,fun j => rootGraph_parity.mp (hy j),hm,hsep,hcst,?_⟩
  have hm' : (∑ j, q j * ((∑ v, C v (y j)) +
      γ * (2 - 3 * diff (y j (r k)) (y j f)))) = ∑ j, q j * ∑ v, C v (y j) := by
    simp only [mul_add,sum_add_distrib,mul_left_comm (q _) γ,← mul_sum _ _ γ,
      comparison_mean hq y,hsep]
    ring
  have hd := h.relabel_root.alternative_critical hF h₆ h₄ o hq hy hm
    (hm'.trans_le hcst) hmono
  rwa [hm'] at hd

#print axioms BalancedTest.critical_levels

end
end RailBridge.Paired
