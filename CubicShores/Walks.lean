import CubicShores.Connectors
import HexagonReduction

/-!
# Nine cubic walks

For each color keep the two other colors. Add a doubled connection
in each of three rows. A spare edge cannot enter a connection.
-/

namespace CubicShores
open Finset RailBridge
open Hexagon (Wiring Slot Walk)

variable {V E : Type} [Fintype E] [DecidableEq E] {w : Wiring V E}
    {c : E → Fin 3}

theorem three_rows (i : Fin 3) (hm : ∀ v, ∃! j, c (w.edge v j) = i)
    (F : Fin 3 → Finset E) (hc : ∀ j,
      Connected w.ends ((univ.filter fun e => c e ≠ i) ∪ F j))
    (D : Finset E)
    (hf : ∀ e, (∑ j, if e ∈ F j then 1 else 0) ≤ if e ∈ D then 0 else 1) :
    ∃ m : Fin 3 → E → ℕ, (∀ j, Walk w (m j)) ∧
      (∀ j e, m j e = 1 ↔ c e ≠ i) ∧
      ∀ e, (∑ j, m j e) ≤ if c e = i then (if e ∈ D then 0 else 2) else 3 := by
  let n (j : Fin 3) (e : E) : ℕ :=
    (if c e = i then 0 else 1) + 2 * (if e ∈ F j then 1 else 0)
  have hcon (j : Fin 3) : ∀ g : V → Bool,
      (∀ e, 0 < n j e → g (w.ends e).1 = g (w.ends e).2) → ∀ v u, g v = g u := by
    intro g hg
    apply hc j g
    intro e he
    apply hg
    rcases mem_union.mp he with h|h
    · simp [n,(mem_filter.mp h).2]
    simp [n,h]
  have hev (j : Fin 3) (v : V) : Even (∑ k, n j (w.edge v k)) := by
    obtain ⟨k,hk,hu⟩ := hm v
    have hh (l : Slot) : c (w.edge v l) = i ↔ l = k :=
      ⟨hu l,by rintro rfl; exact hk⟩
    simp only [n,sum_add_distrib,← mul_sum,hh]
    apply Even.add _ (even_two_mul _)
    fin_cases k <;> exact even_two
  choose m hw hle hpar using fun j => Hexagon.reduce_walk w (n j) (hcon j) (hev j)
  have hs (j : Fin 3) (e : E) : m j e = 1 ↔ c e ≠ i := by
    have hh : m j e % 2 = n j e % 2 := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val (hpar j e)
    have hb := (hw j).bound e
    by_cases h₁ : c e = i <;> by_cases h₂ : e ∈ F j <;> simp [n,h₁,h₂] at hh ⊢ <;> omega
  refine ⟨m,hw,hs,?_⟩
  intro e
  by_cases h : c e = i
  · refine (sum_le_sum (fun j _ => hle j e)).trans ?_
    simp only [n,h,↓reduceIte,zero_add,← mul_sum]
    have hh := hf e
    split <;> split at hh <;> omega
  simp [h,fun j => (hs j e).mpr h]

variable [Fintype V] [DecidableEq V] [Nonempty V]

/-- The three sets of spare edges can depend on the coloring. -/
theorem nine_walks {z : V → Bool} (hz : Bipartite w z) (hn : Noncrossing w)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f) :
    ∃ c : E → Fin 3, (∀ i v, ∃! j, c (w.edge v j) = i) ∧
      ∀ D : Fin 3 → Finset E, (∀ i, (D i).card ≤ 3) →
      ∃ m : Fin 3 → Fin 3 → E → ℕ, (∀ i j, Walk w (m i j)) ∧
        (∀ i j e, m i j e = 1 ↔ c e ≠ i) ∧
        ∀ e, (∑ i, ∑ j, m i j e) ≤ if e ∈ D (c e) then 6 else 8 := by
  obtain ⟨c,hm,hs⟩ := six_exits hz hn hc
  refine ⟨c,hm,?_⟩
  intro D hd
  have hall : Connected w.ends univ := by
    intro f h u v
    by_contra hne
    have h₃ := hc f ⟨u,v,hne⟩
    simp [boundary,jump,fun e => h e (mem_univ _)] at h₃
  choose F hF hcap using fun i => pack_three hall (univ.filter fun e => c e ≠ i) (D i) (hd i)
    (fun f hf h => hs i f hf fun e he => h e (mem_filter.mpr ⟨mem_univ _,he⟩))
  choose m hw hm' hload using fun i => three_rows i (hm i) (F i) (hF i) (D i) (hcap i)
  refine ⟨m,hw,hm',?_⟩
  intro e
  refine (sum_le_sum fun i _ => hload i e).trans ?_
  generalize c e = a
  fin_cases a <;> simp [Fin.sum_univ_three] <;> split <;> decide

#print axioms nine_walks

end CubicShores
