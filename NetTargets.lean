import GridTargets
import NetSites

/-!
# The two four-thirds statements and covers of neighborhoods

The scale of each neighborhood and the ratio of the two scales
can have any lower bound. After their choice the test applies to
all sufficiently large instances. No rate of convergence is necessary.
-/

namespace RailBridge.Layers

open Finset FractionalCuts TSPRealTours PathMinimum

variable {d : ℕ} {g : ℕ → ℕ}

private theorem fit_scales {r s B : ℕ}
    (hd : 0 < d) (hr : B ≤ r) (hs : (64*d+2)*(112*B)+2 ≤ s) (hB : 0 < B) :
    r ≤ 64*d*r ∧ 64*B ≤ 64*d*r ∧ (64*d*r+2)*(112*B)+2 ≤ r*s := by
  have hr' : 0 < r := by omega
  refine ⟨Nat.le_mul_of_pos_left _ (by omega),?_,?_⟩
  · exact Nat.mul_le_mul (by omega : 64 ≤ 64*d) hr
  calc
    _ ≤ (64*d*r + 2*r)*(112*B)+2*r := by gcongr <;> omega
    _ = r*((64*d+2)*(112*B)+2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs

/-- Choose the two scales after the required order of the path problem.
The lower bound on the number of cities can come after the scales. -/
theorem NetCover.paths (H : NetCover d g) (hd : 0 < d)
    (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) : PathTest (4/3) d := by
  intro q hq
  let h := 256*q
  have hh : 512 ≤ h := by unfold h; omega
  let B := h+1
  have hB : 0 < B := by unfold B; omega
  have hsize : 256*B ≤ h*h := by unfold B; nlinarith
  let t := h*h + 4*d + B + (64*d+2)*(112*B)+3
  obtain ⟨r,s,n,hr,hs,hnet⟩ := H t (by unfold t; omega)
  have hr' : B ≤ r := by unfold t at hr; omega
  have hs' : (64*d+2)*(112*B)+2 ≤ s := by unfold t at hs; omega
  obtain ⟨hra,ha,hR⟩ := fit_scales hd hr' hs' hB
  have ht : t ≤ (r*s)^2 :=
    (hr.trans (Nat.le_mul_of_pos_right r (by omega))).trans (Nat.le_self_pow (by decide) _)
  refine ⟨h,by unfold h; omega,dvd_mul_left _ _,?_⟩
  intro V _ _ hv x hx hu z hz f fs fd fp ft fb
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hD : Fintype.card V + Fintype.card (PortName (2*d)) < (r*s)^2 := by
    simp only [PortName,Fintype.card_sum,Fintype.card_fin]
    unfold t at ht
    omega
  obtain ⟨l,hl,hc⟩ := hnet.base_tour hg hd (by omega) hra hB ha (by omega) le_rfl hR
    hD (Classical.arbitrary V) hx hu hz fs fd fp ft fb
  have hb (i j) : (f i j : ℝ) ≤ (B : ℝ) := by exact_mod_cast fb i j
  obtain ⟨P,hP,hp⟩ := pieces_of_tour hv (fun i j => Nat.cast_nonneg _) (by positivity) hb hl
  rw [hv,Nat.cast_mul] at hc
  exact ⟨P,hP,hp.trans hc⟩

theorem paths_iff_net (hd : 0 < d) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    PathTest (4/3) d ↔ NetCover d g :=
  ⟨fun h => (h.box_cover hd _).net,fun h => h.paths hd hg⟩

#print axioms NetCover.paths
#print axioms paths_iff_net

end RailBridge.Layers

namespace SymmetricLimits
open RailBridge.Layers

variable {g : ℕ → ℕ}

/-- Denominator two includes the full half-integral statement. -/
theorem half_integral_iff_net (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    HalfIntegralBound ↔ NetCover 2 g :=
  half_integral_iff_paths.trans (paths_iff_net (by decide) hg)

/-- The general statement permits any fixed cutoff for the denominators. -/
theorem four_thirds_iff_net (b : ℕ) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    FourThirdsBound ↔ ∀ d : ℕ, b < d → NetCover d g := by
  rw [four_thirds_iff_paths b]
  exact forall_congr' fun _ => forall_congr' fun _ => paths_iff_net (by omega) hg

#print axioms four_thirds_iff_net
#print axioms half_integral_iff_net

end SymmetricLimits
