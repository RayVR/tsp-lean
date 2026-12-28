import BoundaryPrices.Pool
import AffordableTest

/-!
# The three rows for one signed price test

The exterior prescribes the root frequencies. Each shore pays the
vertex prices of that shore. Only their sum has to be nonpositive.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {X Y : Type} {f : X → Row E} {h : Y → Row E}

variable {C : Type} [Fintype C] [Fintype X] [Fintype Y]
    {p : C → X → ℝ} {q : C → Y → ℝ} {F : C → X → Row E} {G : C → Y → Row E}

private theorem transfer_root {K J : Type} [Fintype K] [Fintype J]
    {s : Fin 4} {z : K → ℝ} {v : J → ℝ} {U : K → Fin 4} {W : J → Fin 4}
    (hz : ∀ k, 0 ≤ z k) (hm : RootMass s v W)
    (he : ∀ c : Fin 4 → ℝ, ∑ k, z k * c (U k) = ∑ j, v j * c (W j)) :
    RootMass s z U := by
  have eq (r) : (∑ k, if U k = r then z k else 0) =
      ∑ j, if W j = r then v j else 0 := by
    simpa only [mul_ite,mul_one,mul_zero] using he (fun a => if a = r then 1 else 0)
  refine ⟨?_,fun r hr => (eq r).trans (hm.2 r hr)⟩
  intro k hk
  have hzero : (∑ a, if U a = s then z a else 0) = 0 := by
    rw [eq]
    exact sum_eq_zero fun j _ => by split <;> [exact hm.1 j (by assumption); rfl]
  have hnon (a) : 0 ≤ if U a = s then z a else 0 := by split <;> [exact hz a; exact le_rfl]
  have h := single_le_sum (fun a _ => hnon a) (mem_univ k)
  rw [hzero,if_pos hk] at h
  exact le_antisymm h (hz k)

/-- A joint law with a total repair budget supplies a passing triple.
Both the local laws and their common boundary distribution can depend on the prices. -/
theorem pooled_test (hu : u ∉ S)
    (hsame : ∀ t i j, Same g S (F t i) (G t j))
    (hpool : ∃ (Ω : Type) (_ : Fintype Ω) (z : Ω → ℝ) (l : Ω → C)
      (x : Ω → X) (y : Ω → Y) (H : Ω → Finset E),
      (∀ w, 0 ≤ z w) ∧ (∑ w, z w = 1) ∧
      (∀ a : C → X → ℝ, ∀ c : C → Y → ℝ,
        (∑ w, z w * (a (l w) (x w) + c (l w) (y w))) =
          ∑ t, mean (p t) (q t) (a t) (c t)) ∧
      (∀ w, (H w).card ≤ 1 ∧ H w ⊆ inside g S ∪ inside g (Sᶜ.erase u) ∧
        Valid g u ((glue g S (F (l w) (x w)) (G (l w) (y w))).addEdges (H w))) ∧
      ∀ e, (∑ w, if e ∈ (glue g S (F (l w) (x w)) (G (l w) (y w))).H ∪ H w
        then z w else 0) ≤ 1/6)
    {r : Fin 4 → E} {s : Fin 4} (hr : ∀ i, r i ∈ star g u)
    (hroot : RootMass s (fun a : C × Y => q a.1 a.2)
      (fun a => cutState ((G a.1 a.2).x ∘ r)))
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    {P : V → (E → Bool) → ℝ} (hP : ∀ v, StarPrice (star g v) (P v))
    (hprice : ∑ t, mean (p t) (q t)
      (fun i => ∑ v ∈ S, P v (F t i).x)
      (fun j => ∑ v ∈ Sᶜ, P v (G t j).x) ≤ 0) :
    ∃ j y H, testRows g u r s j y H ∧ ∑ k, rowExcess w P (y k) (H k) ≤ 0 := by
  obtain ⟨Ω,hΩ,z,l,x,y,H,hz,h1,hmean,hval,hbudget⟩ := hpool
  let L (a) := glue g S (F (l a) (x a)) (G (l a) (y a))
  have htest : AffordableTest g u r s z (fun a => (L a).x) (fun a => (L a).H ∪ H a) := by
    refine ⟨⟨hz,h1⟩,fun a => (hval a).2.2.1,fun a => (hval a).2.2.2,?_,hbudget⟩
    apply transfer_root hz hroot
    intro c
    have hstar (a) : (L a).x ∘ r = (G (l a) (y a)).x ∘ r :=
      funext fun i => star_right hu (r i) (hr i)
    simp_rw [hstar]
    rw [Fintype.sum_prod_type]
    simpa only [mean,zero_add,mul_zero,sum_const_zero] using
      hmean (fun _ _ => 0) (fun t j => c (cutState ((G t j).x ∘ r)))
  have hsum (a) : (∑ v, P v (L a).x) = (∑ v ∈ S, P v (F (l a) (x a)).x) +
      ∑ v ∈ Sᶜ, P v (G (l a) (y a)).x := by
    rw [← sum_add_sum_compl S]
    congr 1
    · exact sum_congr rfl fun v hv => (hP v).congr ((hsame _ _ _).star_left hv)
    exact sum_congr rfl fun v hv => (hP v).congr (star_right (mem_compl.mp hv))
  obtain ⟨j,Z,B,hrows,hcost⟩ := htest.reply hw (c := fun l => ∑ v, P v l) (by
    simp_rw [hsum]
    exact (hmean (fun t i => ∑ v ∈ S, P v (F t i).x)
      (fun t j => ∑ v ∈ Sᶜ, P v (G t j).x)).trans_le hprice)
  refine ⟨j,Z,B,hrows,?_⟩
  simp only [rowExcess,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact sub_nonpos.mpr hcost

#print axioms pooled_test

end
end RailBridge.ShorePrice
