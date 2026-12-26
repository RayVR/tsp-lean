import FlowBoundary
import EulerBasis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Signs on a cubic flow

Let each edge carry a nonzero linear form on a binary space.
Assume that the three forms at each vertex sum to zero.
At an edge, apply its form to the sum of the two vertex labels.
On a connected graph the possible signs are all vectors of even sum.
-/

namespace RailBridge.CubicSigns
open Finset Module Paired
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E W : Type} [AddCommGroup W] [Module 𝔽 W]

/-- Each edge reads one bit of the difference between the vertex labels. -/
def signs (g : E → V × V) (f : E → Dual 𝔽 W) : (V → W) →ₗ[𝔽] (E → 𝔽) where
  toFun t e := f e (t (g e).1 + t (g e).2)
  map_add' x y := by
    funext e
    simp only [Pi.add_apply,map_add]
    ac_rfl
  map_smul' a x := by
    funext e
    simp only [Pi.smul_apply, RingHom.id_apply, ← smul_add, map_smul]

variable [Fintype E] [DecidableEq V] {g : E → V × V} {f : E → Dual 𝔽 W}

private theorem pair [Fintype V] (g : E → V × V) (f : E → Dual 𝔽 W) (a : E → 𝔽)
    (t : V → W) :
    ∑ e, a e * signs g f t e = ∑ v, (∑ e ∈ star g v, a e • f e) (t v) := by
  simp only [Paired.star, LinearMap.sum_apply, sum_filter, LinearMap.smul_apply, smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  change a e * f e (t (g e).1 + t (g e).2) = _
  rw [map_add,edge_sum_star (g := g) (f := fun v => f e (t v)) e,mul_sum]
  exact sum_congr rfl fun v _ => by split <;> simp

theorem even [Fintype V] (hs : ∀ v, ∑ e ∈ star g v, f e = 0) (t : V → W) :
    ∑ e, signs g f t e = 0 := by
  simpa [hs] using pair g f (fun _ => 1) t

private theorem coefficients (a b c : 𝔽) (x y z : Dual 𝔽 W)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hs : x + y + z = 0) (ha : a • x + b • y + c • z = 0) :
    a = b ∧ a = c := by
  have hxy : x + y ≠ 0 := fun he => hz (by simpa [he] using hs)
  have hxz : x + z ≠ 0 := fun he => hy (by rw [add_right_comm, he, zero_add] at hs; exact hs)
  have hyz : y + z ≠ 0 := fun he => hx (by rw [add_assoc, he, add_zero] at hs; exact hs)
  have bit : ∀ x : 𝔽, x = 0 ∨ x = 1 := by decide
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> rcases bit c with rfl|rfl <;>
    simp_all only [one_smul, zero_smul, add_zero, zero_add, not_false_eq_true, and_self]

variable [DecidableEq E]

private theorem local_constant
    (hd : ∀ v, (star g v).card = 3)
    (hn : ∀ e, f e ≠ 0) (hs : ∀ v, ∑ e ∈ star g v, f e = 0)
    {a : E → 𝔽} (ha : ∀ v, ∑ e ∈ star g v, a e • f e = 0) (v : V) :
    ∃ c : 𝔽, ∀ e ∈ star g v, a e = c := by
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := card_eq_three.mp (hd v)
  have h := hs v
  have k := ha v
  simp [he,hxy,hxz,hyz,← add_assoc] at h k
  obtain ⟨h₁,h₂⟩ := coefficients _ _ _ _ _ _ (hn x) (hn y) (hn z) h k
  refine ⟨a x,?_⟩
  simp [he, ← h₁, ← h₂]

private theorem constant [Fintype V]
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hc : Connected g univ)
    (hd : ∀ v, (star g v).card = 3)
    (hn : ∀ e, f e ≠ 0) (hs : ∀ v, ∑ e ∈ star g v, f e = 0)
    {a : E → 𝔽} (ha : ∀ t, ∑ e, a e * signs g f t e = 0) (e₀ : E) :
    ∀ e, a e = a e₀ := by
  have hb (v : V) : ∑ e ∈ star g v, a e • f e = 0 := by
    ext x
    have h := ha (Pi.single v x)
    rw [pair] at h
    simpa [Pi.single_apply,apply_ite] using h
  choose c h using local_constant hd hn hs hb
  have h₁ (e : E) : a e = c (g e).1 := h _ _ (Turns.end_stars hg e).1
  have h₂ (e : E) : a e = c (g e).2 := h _ _ (Turns.end_stars hg e).2
  intro e
  rw [h₁ e,h₁ e₀]
  exact Turns.label_const hc c (fun i _ => (h₁ i).symm.trans (h₂ i)) _ _

variable [Fintype V]

/-- The translation equations have only the total parity constraint. -/
theorem signs_iff
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hc : Connected g univ)
    (hd : ∀ v, (star g v).card = 3)
    (hn : ∀ e, f e ≠ 0) (hs : ∀ v, ∑ e ∈ star g v, f e = 0)
    (b : E → 𝔽) : (∃ t, signs g f t = b) ↔ ∑ e, b e = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    exact even hs t
  intro hb
  change b ∈ LinearMap.range (signs g f)
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let a (e : E) := φ (Pi.single e 1)
  have ev (x : E → 𝔽) : φ x = ∑ e, a e * x e := by
    conv => lhs; rw [← univ_sum_single x,map_sum]
    apply sum_congr rfl
    intro e _
    have h : Pi.single e (x e) = x e • (Pi.single e 1 : E → 𝔽) := by
      funext j
      by_cases he : j = e <;> simp [Pi.single_apply,he]
    rw [h,map_smul,smul_eq_mul,mul_comm]
  have ha (t : V → W) : ∑ e, a e * signs g f t e = 0 :=
    (ev _).symm.trans ((Submodule.mem_dualAnnihilator _).mp hφ _ ⟨t,rfl⟩)
  rw [ev]
  cases isEmpty_or_nonempty E with
  | inl _ => simp
  | inr h =>
    obtain ⟨e₀⟩ := h
    have he := constant hg hc hd hn hs ha e₀
    simp_rw [he,← mul_sum,hb,mul_zero]

#print axioms signs_iff

end
end RailBridge.CubicSigns
