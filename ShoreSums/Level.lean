import ShoreSums.Boundaries
import FactorContacts.Average
import FactorSwaps.SixPrice

/-!
# Uniform cycles and the aggregate cost of the large parts

The root saves one quarter for a complementary pair.
This cancels the first set in the boundary sum.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {R : Finset V} {w r : ℕ}
open CycleMixture

def outsideSize (A : Finset V) := if 4 ≤ A.card then 0 else A.card

theorem outside_sum (g : E → V × V) (D : Finset E) :
    ∑ A ∈ (clusters g D univ).parts, outsideSize A = (large g D)ᶜ.card := by
  let f (v : V) := if v ∈ (large g D)ᶜ then 1 else 0
  have he : ∑ v, f v = (large g D)ᶜ.card := by
    unfold f
    rw [← card_filter,filter_mem_eq_inter,univ_inter]
  rw [← he,← sum_parts g D f]
  refine sum_congr rfl fun A ha => ?_
  have h (v) (hv : v ∈ A) : f v = if 4 ≤ A.card then 0 else 1 := by
    simp [f,part_large ha hv,ite_not]
  rw [sum_congr rfl h,sum_const,smul_eq_mul]
  unfold outsideSize
  split <;> simp

/-- The uniform pair charge is this integer divided by four times w. -/
def uniformUnits (g : E → V × V) (w r : ℕ) (A : Finset V) : ℕ :=
  if 4 ≤ A.card then r * (border g A).card else w + if A.card = 1 then w else 0

private theorem unit_sum (g : E → V × V) (w r : ℕ) (D : Finset E) :
    let F := (clusters g D univ).parts
    (∑ A ∈ F, uniformUnits g w r A) + w * largeCount g D =
      w * (F.card + (F.filter fun A => A.card = 1).card) +
        r * ∑ A ∈ F.filter fun A => 4 ≤ A.card, (border g A).card := by
  intro F
  have he : w * F.card = ∑ _A ∈ F, w := by rw [sum_const,smul_eq_mul,mul_comm]
  rw [mul_add,he,largeCount]
  change _ + w * (F.filter _).card = _
  simp only [card_filter,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  unfold uniformUnits
  split_ifs <;> omega

theorem ShoreSum.uniform [Nonempty V] (hw : ShoreSum g w r) (hw' : 0 < w)
    (hg : Quartic g)
    (h₆ : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ Aᶜ.card → 6 ≤ (border g A).card)
    (D : Finset E) :
    2 * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) ≤
      ((∑ A ∈ (clusters g D univ).parts, (uniformUnits g w r A : ℝ)) +
        (large g D)ᶜ.card) / (4 * w) := by
  let F := (clusters g D univ).parts
  have he := CycleMidpoint.quartic_even hg
  have hu := mixed_rank (cycle_law (quartic_joins hg)) D (by simpa [Paired.star,border] using hg.degree)
    (fun A ha hb => ⟨h₆ A ha hb,even_border he A⟩)
  have h₀ := hw.free D
  have h₁ := unit_sum g w r D
  have h₂ : w * (F.card + (F.filter fun A => A.card = 1).card) ≤
      w + (∑ A ∈ F, uniformUnits g w r A) + (large g D)ᶜ.card := by
    unfold F
    omega
  have h₃ : (w:ℝ) * (F.card + ((F.filter fun A => A.card = 1).card:ℝ)) ≤
      w + (∑ A ∈ F, (uniformUnits g w r A : ℝ)) + (large g D)ᶜ.card := by
    exact_mod_cast h₂
  dsimp only at hu
  refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  unfold F at h₃
  linarith only [h₃]

#print axioms ShoreSum.uniform

end
end RailBridge.FactorSwap
