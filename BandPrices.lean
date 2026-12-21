import BandLaw
import BandAverage

/-!
# A repair allowance of one twelfth on the square of a cycle

Use the cheapest sample for each root state. A color exchange gives the specified
port colors. The state prices and the two connectivity tests stay the same.
-/

namespace RailBridge.Paired.CycleBand
open Finset
noncomputable section
variable {m : ℕ}

private theorem flip (hm : 7 ≤ m) {x : Edge m → Bool} (hx : Parity graph x) (b : Bool) :
    Parity graph (fun d => x d ^^ b) := by
  have h : ∀ (v : Fin 4 → Bool) (a : Bool), Even (∑ i, (v i).toNat) →
      Even (∑ i, (v i ^^ a).toNat) := by decide
  intro i
  have hi := hx i
  rw [← ports_star hm i, sum_image (ports_inj hm i).injOn] at hi ⊢
  exact h (x ∘ ports i) b hi

theorem twelve_prices (hm : 7 ≤ m) (w : Edge m → ℝ)
    (C : City m → (Edge m → Bool) → ℝ)
    (hC : ∀ i, StarPrice (star graph i) (C i)) (h0 : C 0 = fun _ => 0) :
    ∃ P, StarPrice (star graph (0 : City m)) P ∧ ∀ y : Edge m → Bool,
      Even (∑ e ∈ star graph 0, (y e).toNat) →
      ∃ x F, Parity graph x ∧ (∀ d ∈ star graph 0, x d = y d) ∧
        (∀ b, Away graph 0 (color x b ∪ F)) ∧
        12 * (∑ e ∈ F, w e) + ∑ i, C i x ≤ (∑ e, w e) + P y := by
  obtain ⟨X,H,hx,hconn,hh,hl⟩ := twelve_samples hm
  obtain ⟨t,ht,hp⟩ := state_prices hm X H hx hh hl w C hC h0
  let x := fun j => X (t j).1 (t j).2
  let F := fun j => H (t j).1 (t j).2
  let z := fun j => 12 * (∑ e ∈ F j, w e) + (∑ i, C i (x j)) - ∑ e, w e
  refine ⟨fun y => z (cutState (y ∘ ports 0)),
    ⟨ports 0,ports_inj hm 0,ports_star hm 0,z,hp,fun _ => rfl⟩,?_⟩
  intro y hy
  let s := cutState (y ∘ ports 0)
  have hx' : Parity graph (x s) := hx _ _
  have he := hx' 0
  rw [← ports_star hm 0, sum_image (ports_inj hm 0).injOn] at hy he
  obtain ⟨b,hb⟩ := state_flip (x s ∘ ports 0) (y ∘ ports 0) he hy (ht s)
  let Y := fun e => x s e ^^ b
  refine ⟨Y,F s,flip hm hx' b,?_,?_,?_⟩
  · intro d hd
    rw [← ports_star hm 0] at hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact hb i
  · intro a
    have hs : color Y a = color (x s) (a ^^ b) := by
      ext d
      simp only [color,mem_filter,mem_univ,true_and,Y]
      cases b <;> cases a <;> cases x s d <;> decide
    rw [hs]
    exact hconn (t s).1 (t s).2 _
  · have hs (i : City m) : C i Y = C i (x s) := by
      obtain ⟨q,_,_,_,_,hq⟩ := hC i
      rw [hq,hq,show cutState (Y ∘ q) = cutState (x s ∘ q) from cutState_flip _ b]
    simp_rw [hs]
    change 12 * (∑ e ∈ F s, w e) + (∑ i, C i (x s)) ≤ (∑ e, w e) + z s
    unfold z
    exact le_of_eq (by ring)

theorem rooted_prices (hm : 7 ≤ m) : RootedPrices (graph (m := m)) 0 := by
  intro w hw C hC h0
  obtain ⟨P,hP,h⟩ := twelve_prices hm w C hC h0
  refine ⟨P,hP,?_⟩
  intro y hy
  obtain ⟨x,F,hx,hs,hconn,hcost⟩ := h y hy
  refine ⟨x,F,hx,hs,hconn,?_⟩
  have hf : 0 ≤ ∑ e ∈ F, w e := sum_nonneg fun e _ => hw e
  linarith only [hf,hcost]

#print axioms twelve_prices
#print axioms rooted_prices
end
end RailBridge.Paired.CycleBand
