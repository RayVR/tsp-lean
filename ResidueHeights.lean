import AssignmentPrices
import ResidueAssignment

/-!
# Real heights for prescribed increments

Each city changes the label by a fixed group element.
Select one initial label at each city. The assignment problem then
has the same bound as the sum of the changes in height.
Each label has its own function with Lipschitz constant one.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

variable {V G : Type} [Fintype V] [AddCommGroup G] {c : V → V → ℝ}
  {d a : V → G} {B : ℝ}

/-- The label assignment precedes the choice of all the height functions. -/
def Heights (c : V → V → ℝ) (d : V → G) (B : ℝ) : Prop :=
  ∃ a : V → G, ∀ F : G → V → ℝ,
    (∀ b i j, F b i - F b j ≤ c i j) →
    (∑ i, (F (a i + d i) i - F (a i) i)) ≤ B

theorem rise_le {P : Equiv.Perm V} (ha : ∀ i, a (P i) = a i + d i)
    {F : G → V → ℝ} (hf : ∀ b i j, F b i - F b j ≤ c i j) :
    (∑ i, (F (a i + d i) i - F (a i) i)) ≤ ∑ i, c i (P i) := by
  rw [sum_sub_distrib,← Equiv.sum_comp P (fun i => F (a i) i),← sum_sub_distrib]
  exact sum_le_sum fun i _ => by rw [ha]; exact hf _ _ _

variable [Nonempty V]

/-- Extend row prices by cones. A missing label imposes no condition on a row. -/
private theorem cones (hn : ∀ i j, 0 ≤ c i j) (hz : ∀ i, c i i = 0) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    {p q : V → ℝ} (hp : ∀ i j, a j = a i + d i → p i ≤ c i j + q j) :
    ∃ F : G → V → ℝ, (∀ b i j, F b i - F b j ≤ c i j) ∧
      (∀ i, p i ≤ F (a i + d i) i) ∧ (∀ j, F (a j) j ≤ q j) := by
  classical
  obtain ⟨u,_,hu⟩ := exists_min_image univ q univ_nonempty
  let peak (b : G) (x i : V) := (if b = a i + d i then p i else q u) - c i x
  choose r _ hr using fun b x => exists_max_image univ (peak b x) univ_nonempty
  let F (b : G) (x : V) := peak b x (r b x)
  have hm (b x i) : peak b x i ≤ F b x := hr b x i (mem_univ _)
  refine ⟨F,?_,?_,?_⟩
  · intro b i j
    have hi := hm b j (r b i)
    change peak b i (r b i) - F b j ≤ _
    unfold peak at hi ⊢
    linarith only [hi,ht (r b i) i j]
  · intro i
    refine le_trans ?_ (hm _ _ i)
    simp [peak,hz]
  intro j
  let i := r (a j) j
  change peak (a j) j i ≤ _
  unfold peak
  split
  · next he => linarith only [hp i j he]
  linarith only [hu j (mem_univ j),hn i j]

variable [DecidableEq V]

/-- The height inequality and the fractional assignment are equivalent at each bound. -/
theorem heights_iff_assignment (hz : ∀ i, c i i = 0) (hn : ∀ i j, 0 ≤ c i j)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    Heights c d B ↔ Assignment c d B := by
  constructor
  · rintro ⟨a,ha⟩
    have hp (w : V → V → ℝ) (hw : ∀ i j, a j = a i + d i → w i j = c i j) :
        ∃ P : Equiv.Perm V, (∑ i, w i (P i)) ≤ B := by
      apply perm_of_prices
      intro p q hp
      obtain ⟨F,hF,hl,hu⟩ := cones (a := a) (d := d) (p := p) (q := q) hn hz ht
        (fun i j hij => by rw [← hw i j hij]; exact hp i j)
      rw [← sum_sub_distrib]
      exact (sum_le_sum fun i _ => sub_le_sub (hl i) (hu i)).trans (ha F hF)
    obtain ⟨P,hP,hc⟩ := permitted_perm hn hp
    exact of_perm hP hc
  intro h
  obtain ⟨a,P,ha,hc⟩ := h.permutation hn
  exact ⟨a,fun _ hf => (rise_le ha hf).trans hc⟩

#print axioms heights_iff_assignment

end
end RailBridge.Residues
