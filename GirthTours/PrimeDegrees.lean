import ExpanderTours
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# The degrees one more than a prime suffice

For each denominator a larger tested denominator is a multiple of it.
Dirichlet's theorem supplies the prime in the required residue class.
-/

namespace SymmetricLimits
open RailBridge.Layers

theorem prime_degrees (b : ℕ)
    (H : ∀ d : ℕ, b < d → 2 ≤ d → (d+d-1).Prime → ExpanderTest d) :
    FourThirdsBound := by
  apply (four_thirds_iff_paths 1).mpr
  intro h hh
  haveI : NeZero (2*h) := ⟨by omega⟩
  obtain ⟨p,hp,hp',he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (q := 2*h) (a := -1) (by simp) (2*b + 2)
  have hm : 2*h ∣ p+1 := by
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Nat.cast_add,Nat.cast_one,he,neg_add_cancel]
  obtain ⟨t,ht⟩ := hm
  let d := h*t
  have he' : p+1 = d+d := ht.trans (by unfold d; ring)
  have hd : 2 ≤ d := by omega
  have hp'' : (d+d-1).Prime := by rwa [show d+d-1 = p by omega]
  have hd' := (paths_iff_expanders hd).mpr (H d (by omega) hd hp'')
  apply (fixed_iff_paths (by norm_num : (0:ℝ) ≤ 4/3) (show 0 < h by omega)).mp
  have H' := (fixed_iff_paths (by norm_num : (0:ℝ) ≤ 4/3) (show 0 < d by omega)).mpr hd'
  intro V _ _ hn r x hx hs
  refine H' V hn r x hx ?_
  intro i j
  obtain ⟨n,heq⟩ := hs i j
  refine ⟨t*n,?_⟩
  rw [show d = t*h by unfold d; exact mul_comm _ _,Nat.cast_mul,mul_assoc,heq,Nat.cast_mul]

#print axioms prime_degrees

end SymmetricLimits
