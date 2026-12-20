import SwitchCost
import GroupedRepair

/-!
# Links in triples

Each bridge and its two switches make one triple.
Two links in each triple suffice to include each switch or its bridge.
-/

namespace CircuitSwitch

open Finset RailBridge
open scoped Classical

/-- The free pairs in `Links R I`. -/
noncomputable def freePairs (R I : Type) [Fintype R] [Fintype I] : Finset (Links R I) :=
  univ.filter fun | .inr (.inl _) => true | _ => false

/-- Select bridges and switches from triples with two links in each triple. -/
theorem triple_links {I R V : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    (g : Links R I → V × V) (m : I → R)
    (hm : ∀ r, (univ.filter fun i => m i = r).card = 2)
    (a cst : I → ℝ)
    (hcut : ∀ f : V → Bool, (∃ i j, f i ≠ f j) →
      (∀ e ∈ freePairs R I, f (g e).1 = f (g e).2) →
      3 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card) :
    ∃ (B : Finset R) (T : Finset I),
      (∀ i, i ∈ T ∨ m i ∈ B) ∧
      (∀ f : V → Bool, (∀ e ∈ freePairs R I, f (g e).1 = f (g e).2) →
        (∀ e ∈ B, f (g (.inl e)).1 = f (g (.inl e)).2) →
        (∀ i ∈ T, f (g (.inr (.inr i))).1 = f (g (.inr (.inr i))).2) →
        ∀ u v, f u = f v) ∧
      (∑ i, ((if i ∈ T then a i else 0) + (if m i ∈ B then cst i else 0))) ≤
        ∑ i, 2 / 3 * (a i + cst i) := by
  let c : Links R I → Option R
    | .inl r => some r
    | .inr (.inl _) => none
    | .inr (.inr i) => some (m i)
  have hc_card : ∀ r : R, (univ.filter fun e => c e = some r).card = 3 := by
    intro r
    have hset : (univ.filter fun e => c e = some r) =
        insert (.inl r) ((univ.filter fun i => m i = r).image fun i => .inr (.inr i)) := by
      ext e
      rcases e with r' | ⟨i, b⟩ | i <;> simp [c]
    rw [hset, card_insert_of_not_mem, card_image_of_injective, hm r]
    · intro i j hij
      exact Sum.inr.inj (Sum.inr.inj hij)
    · simp
  have hc_none : ∀ e, c e = none ↔ e ∈ freePairs R I := by
    rintro (r | ⟨i, b⟩ | i) <;> simp [c, freePairs]
  let w : Links R I → ℝ
    | .inl r => ∑ i ∈ univ.filter (fun i => m i = r), cst i
    | .inr (.inl _) => 0
    | .inr (.inr i) => a i
  obtain ⟨F, hconn, hcard, hcost⟩ := grouped_repair g (freePairs R I) hcut c hc_card hc_none w
  let B : Finset R := univ.filter fun r => (.inl r : Links R I) ∈ F
  let T : Finset I := univ.filter fun i => (.inr (.inr i) : Links R I) ∈ F
  refine ⟨B, T, ?_, ?_, ?_⟩
  · intro i
    by_cases hiT : i ∈ T
    · exact Or.inl hiT
    by_cases hmB : m i ∈ B
    · exact Or.inr hmB
    have hi : (.inr (.inr i) : Links R I) ∉ F := by simpa [T] using hiT
    have hb : (.inl (m i) : Links R I) ∉ F := by simpa [B] using hmB
    have hsub : insert (.inl (m i) : Links R I)
        (insert (.inr (.inr i) : Links R I) (F.filter fun e => c e = some (m i))) ⊆
        univ.filter fun e => c e = some (m i) := by
      intro e he
      simp only [mem_insert, mem_filter, mem_univ, true_and] at he ⊢
      rcases he with rfl | rfl | ⟨_, hc⟩
      · rfl
      · rfl
      · exact hc
    have hle := card_le_card hsub
    rw [card_insert_of_not_mem, card_insert_of_not_mem, hcard (m i), hc_card (m i)] at hle
    · omega
    · simp [hi]
    · simp [hb]
  · intro f hfree hB hT
    apply hconn f
    intro e he
    rcases mem_union.mp he with he | he
    · exact hfree e he
    · rcases e with r | ⟨i, b⟩ | i
      · exact hB r (by simpa [B] using he)
      · exact hfree (.inr (.inl (i, b))) (by simp [freePairs])
      · exact hT i (by simpa [T] using he)
  · have hlhs : (∑ e ∈ F, w e) =
        ∑ i, ((if i ∈ T then a i else 0) + (if m i ∈ B then cst i else 0)) := by
      have hBsum : (∑ r : R, if (.inl r : Links R I) ∈ F then w (.inl r) else 0) =
          ∑ i : I, if m i ∈ B then cst i else 0 := by
        calc
          _ = ∑ r : R, ∑ i ∈ univ.filter (fun i => m i = r), if m i ∈ B then cst i else 0 := by
            refine sum_congr rfl fun r _ => ?_
            by_cases hr : (.inl r : Links R I) ∈ F
            · have hrB : r ∈ B := by simpa [B] using hr
              rw [if_pos hr]
              refine sum_congr rfl fun i hi => ?_
              have hm_eq : m i = r := (mem_filter.mp hi).2
              rw [if_pos (hm_eq ▸ hrB)]
            · have hrB : r ∉ B := by simpa [B] using hr
              rw [if_neg hr]
              symm
              refine sum_eq_zero fun i hi => ?_
              have hm_eq : m i = r := (mem_filter.mp hi).2
              rw [if_neg (hm_eq ▸ hrB)]
          _ = ∑ i : I, if m i ∈ B then cst i else 0 :=
            sum_fiberwise univ m (fun i => if m i ∈ B then cst i else 0)
      calc
        (∑ e ∈ F, w e) = ∑ e : Links R I, if e ∈ F then w e else 0 := by
          rw [← sum_filter]; simp
        _ = (∑ r : R, if (.inl r : Links R I) ∈ F then w (.inl r) else 0) +
            ∑ i : I, if (.inr (.inr i) : Links R I) ∈ F then a i else 0 := by
          simp only [Links, Fintype.sum_sum_type, w, ite_self, sum_const_zero, zero_add]
        _ = (∑ i : I, if m i ∈ B then cst i else 0) + ∑ i : I, if i ∈ T then a i else 0 := by
          rw [hBsum]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          simp [T]
        _ = ∑ i, ((if i ∈ T then a i else 0) + (if m i ∈ B then cst i else 0)) := by
          rw [add_comm, ← sum_add_distrib]
    have hrhs : (∑ e ∈ (freePairs R I)ᶜ, w e) = ∑ i, (a i + cst i) := by
      calc
        (∑ e ∈ (freePairs R I)ᶜ, w e) =
            ∑ e : Links R I, if e ∈ (freePairs R I)ᶜ then w e else 0 := by
          rw [sum_ite_mem, univ_inter]
        _ = (∑ r : R, ∑ i ∈ univ.filter (fun i => m i = r), cst i) + ∑ i : I, a i := by
          simp [Links, Fintype.sum_sum_type, w, freePairs]
        _ = (∑ i : I, cst i) + ∑ i : I, a i := by
          rw [sum_fiberwise univ m cst]
        _ = ∑ i, (a i + cst i) := by
          rw [add_comm, ← sum_add_distrib]
    rw [hlhs, hrhs, mul_sum] at hcost
    exact hcost

#print axioms triple_links

end CircuitSwitch
