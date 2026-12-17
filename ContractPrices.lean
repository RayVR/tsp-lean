import ArmPrice
import CellTransport

/-!
# Removal of one neutral vertex

Each vertex of the selected cell has the same internal position and leaf length.
The leaf length equals a multiple of the denominator. Removal reduces
the cost and the rounded target by the same integer.
-/

namespace HalfCuts
open FractionalCuts Finset
noncomputable section

variable {V W Z : Type} [Fintype V] [Fintype W]
variable {U : V → V → V → ℝ} {T : W → W → W → ℝ}
variable {p : V → Z} {g : W → Z} {u : Z}

private theorem pay_pair (U : V → V → V → ℝ) (f : V → V → ℝ) :
    payment U (fun a b _ => f a b) = 2 * objective f (used U) := by
  simp only [payment,objective,used,← Finset.mul_sum]
  ring

theorem transport_cost (hp : ∀ f : Z → Z → Z → ℝ,
    payment T (fun a b c => f (g a) (g b) (g c)) =
      payment U (fun a b c => f (p a) (p b) (p c)) - 2 * f u u u)
    (C : Z → Z → ℝ) :
    objective (fun a b => C (p a) (p b)) (used U) =
      objective (fun a b => C (g a) (g b)) (used T) + C u u := by
  have h := hp fun i j _ => C i j
  rw [pay_pair,pay_pair] at h
  linarith

variable [DecidableEq V] [DecidableEq W]

theorem contract_prices (ht : TripleWeights T)
    (hw : 3 ≤ Fintype.card W)
    (hn : ∀ q : Z → ℕ, (∑ a, q (p a)) = (∑ b, q (g b)) + q u)
    (hp : ∀ f : Z → Z → Z → ℝ,
      payment T (fun a b c => f (g a) (g b) (g c)) =
        payment U (fun a b c => f (p a) (p b) (p c)) - 2 * f u u u)
    (hs : Function.Surjective g)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V))
    (hl : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ) (q : V → ℕ)
    (he : ∀ a b, Even (lengthSum L a b + q a + q b))
    (e : Z → V) (hD : ∀ v, lengthSum L (e (p v)) v = 0)
    (hq : ∀ v, q (e (p v)) = q v) (hneutral : k ∣ q (e u))
    (hr : Denominator k (used T)) :
    (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ) ≤
      objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) (used U) := by
  obtain ⟨d,hd⟩ := hneutral
  let C := fun i j => (armPrice k q (lengthSum L) (e i) (e j) : ℝ)
  have hc : C u u = d := by
    have hz : lengthSum L (e u) (e u) = 0 := by simp [lengthSum,across]
    have hv : (k*d + k*d)/2 = k*d := by omega
    have hdiv := ceilDiv_add_mul 0 d k hk
    simp [C,armPrice,hz,hd,hv,show k*d ⌈/⌉ k = d by simpa using hdiv]
  have hlen (a b : V) : lengthSum L (e (p a)) (e (p b)) = lengthSum L a b := by
    have h1 := lengthSum_triangle L (e (p a)) a (e (p b))
    have h2 := lengthSum_triangle L a b (e (p b))
    have h3 := lengthSum_triangle L a (e (p a)) b
    have h4 := lengthSum_triangle L (e (p a)) (e (p b)) b
    rw [length_symm L b (e (p b))] at h2
    rw [length_symm L a (e (p a))] at h3
    have := hD a
    have := hD b
    omega
  have hcost := transport_cost hp C
  rw [hc] at hcost
  have horig : (fun a b => C (p a) (p b)) =
      fun a b => (armPrice k q (lengthSum L) a b : ℝ) := by
    funext a b
    simp only [C,armPrice,hlen,hq]
  have hcnt := hn (fun i => q (e i))
  simp only [hq,hd] at hcnt
  have hwit (v : V) : ∃ w, lengthSum L (e (g w)) v = 0 := by
    obtain ⟨w,h⟩ := hs (p v)
    exact ⟨w,by rw [h,hD]⟩
  have hnew := hr.arms ht.feasible hw hk L hl (fun w => e (g w)) hwit
    (fun w => q (e (g w))) (fun a b => he _ _)
  rw [← horig,hcost,hcnt,← add_assoc,ceilDiv_add_mul _ _ _ hk,Nat.cast_add]
  exact add_le_add_right hnew _

#print axioms contract_prices
end
end HalfCuts
