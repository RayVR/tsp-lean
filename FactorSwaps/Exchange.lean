import FactorSwaps.Overlap

/-!
# Exchange two colors on one cycle

Use the pairs 01 and 02. At the specified vertex, exchange 0 and 1
on its cycle of the first pair. If each cycle has length equal to the girth,
the exchange gives a longer cycle for the second pair.
-/

namespace RailBridge.FactorSwap
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {n : ℕ} {X Y : Finset E} {A B : Finset V} {v : V}
    {k l : E → Fin 4}

open EvenComplements

/-- The edges of colors zero and one. -/
def firstPair (k : E → Fin 4) := color (cut k 0) true

/-- The edges of colors zero and two. -/
def nextPair (k : E → Fin 4) := color (cut k 1) true

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
@[simp] theorem first_iff {e : E} : e ∈ firstPair k ↔ k e = 0 ∨ k e = 1 := by
  simp [firstPair,color,cut,pattern]

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
@[simp] theorem next_iff {e : E} : e ∈ nextPair k ↔ k e = 0 ∨ k e = 2 := by
  simp [nextPair,color,cut,pattern]

theorem first_two (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : Proper g k) : Two g (firstPair k) :=
  Ten.regular_two hl fun v => two_at_star hp v 0 true

theorem next_two (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : Proper g k) : Two g (nextPair k) :=
  Ten.regular_two hl fun v => two_at_star hp v 1 true

omit [Fintype V] [DecidableEq E] in
theorem incident_star (hl : ∀ e, (g e).1 ≠ (g e).2) {e : E} :
    e ∈ star g v ↔ Incident g e v := by
  have := hl e
  simp only [Paired.star,mem_filter,mem_univ,true_and,Incident]
  by_cases h : (g e).1 = v
  · simp [← h,this,Ne.symm this]
  simp [h,Ne.symm h,eq_comm]

omit [Fintype V] in
theorem common (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : Proper g k) :
    CommonMatching g (firstPair k) (nextPair k) := by
  intro e he f hf v hev hfv
  have h (a : E) (ha : a ∈ firstPair k ∩ nextPair k) (hav : Incident g a v) :
      a ∈ edges k 0 ∩ star g v := by
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,(incident_star hl).mpr hav⟩
    simp only [mem_inter,first_iff,next_iff] at ha
    omega
  exact card_le_one_iff.mp (hp.star v 0).le (h _ he hev) (h _ hf hfv)

omit [Fintype V] in
theorem proper_permute (hp : Proper g k) (π : Equiv.Perm (Fin 4)) :
    Proper g (π ∘ k) := by
  intro v
  obtain ⟨a,ha,hs,hk⟩ := hp v
  refine ⟨a ∘ π.symm,ha.comp π.symm.injective,?_,fun i => by simp [hk]⟩
  have he : univ.image π.symm = univ := eq_univ_of_forall fun i =>
    mem_image.mpr ⟨π i,mem_univ _,π.symm_apply_apply i⟩
  rw [← image_image,he,hs]

omit [Fintype V] in
theorem proper_local (hp : Proper g k)
    (h : ∀ v, ∃ π : Equiv.Perm (Fin 4), ∀ e ∈ star g v, l e = π (k e)) :
    Proper g l := by
  intro v
  obtain ⟨π,hπ⟩ := h v
  obtain ⟨a,ha,hs,hk⟩ := proper_permute hp π v
  exact ⟨a,ha,hs,fun i =>
    (hπ _ (hs ▸ mem_image_of_mem a (mem_univ i))).trans (hk i)⟩

def exchange (g : E → V × V) (v : V) (k : E → Fin 4) (e : E) : Fin 4 :=
  if (g e).1 ∈ cell g (firstPair k) v then Equiv.swap 0 1 (k e) else k e

theorem exchange_first (g : E → V × V) (v : V) (k : E → Fin 4) :
    firstPair (exchange g v k) = firstPair k := by
  ext e
  rw [first_iff,first_iff]
  unfold exchange
  split
  · generalize k e = x
    revert x
    decide
  rfl

theorem exchange_twice (g : E → V × V) (v : V) : Function.Involutive (exchange g v) := by
  intro k
  funext e
  simp only [exchange,exchange_first]
  split <;> simp

theorem exchange_at (hl : ∀ e, (g e).1 ≠ (g e).2)
    (k : E → Fin 4) (v w : V) {e : E} (h : e ∈ star g w) :
    exchange g v k e =
      (if w ∈ cell g (firstPair k) v then Equiv.swap 0 1 else Equiv.refl (Fin 4)) (k e) := by
  unfold exchange
  by_cases ha : e ∈ firstPair k
  · have he : (g e).1 ∈ cell g (firstPair k) v ↔ w ∈ cell g (firstPair k) v := by
      rcases (incident_star hl).mp h with rfl|rfl
      · rfl
      exact cell_closed g (firstPair k) v e ha
    by_cases hh : w ∈ cell g (firstPair k) v
    · rw [if_pos (he.mpr hh),if_pos hh]
    rw [if_neg (mt he.mp hh),if_neg hh]
    rfl
  simp only [first_iff,not_or] at ha
  split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]

theorem exchange_proper (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : Proper g k) (v : V) : Proper g (exchange g v k) :=
  proper_local hp fun w => ⟨_,fun _ he => exchange_at hl k v w he⟩

theorem lost_edge {j : E} (hj : j ∈ nextPair k) (hn : j ∉ nextPair (exchange g v k)) :
    j ∈ firstPair k ∩ inside g (cell g (firstPair k) v) := by
  simp only [next_iff,exchange] at hn
  split at hn
  · rename_i h
    have h1 : j ∈ firstPair k := by
      rw [first_iff]
      rcases next_iff.mp hj with h0|h2
      · exact .inl h0
      exact (hn (.inr (by rw [h2]; decide))).elim
    exact mem_inter.mpr ⟨h1,mem_inside.mpr ⟨h,(cell_closed g _ v _ h1).mp h⟩⟩
  exact (hn (next_iff.mp hj)).elim

#print axioms exchange_proper

theorem cell_edge (hl : ∀ e, (g e).1 ≠ (g e).2)
    {e : E} (he : e ∈ star g v) (hx : e ∈ X) :
    e ∈ X ∩ inside g (cell g X v) := by
  refine mem_inter.mpr ⟨hx,mem_inside.mpr ?_⟩
  have hv := mem_cell g X v
  have hi := cell_closed g X v e hx
  rcases (incident_star hl).mp he with rfl|rfl
  · exact ⟨hv,hi.mp hv⟩
  exact ⟨hi.mpr hv,hv⟩

/-- A switch with one lost edge forces a return path of length at least n - 1. -/
theorem Girth.exchange_length (hg : Girth g n)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : Proper g k)
    (hy : (cell g (nextPair k) v).card ≤ n)
    (hcommon : ∀ e f, e ∈ firstPair k ∩ inside g (cell g (firstPair k) v) →
      e ∈ nextPair k ∩ inside g (cell g (nextPair k) v) →
      f ∈ firstPair k ∩ inside g (cell g (firstPair k) v) →
      f ∈ nextPair k ∩ inside g (cell g (nextPair k) v) → e = f) :
    2 * n ≤ (cell g (nextPair (exchange g v k)) v).card + 2 := by
  obtain ⟨a,_,hs,hk⟩ := hp v
  let e := a 0
  have he : e ∈ star g v := hs ▸ mem_image_of_mem a (mem_univ 0)
  have h0 : k e = 0 := hk 0
  have heX := cell_edge (X := firstPair k) hl he (first_iff.mpr (.inl h0))
  have heY := cell_edge (X := nextPair k) hl he (next_iff.mpr (.inl h0))
  refine hg.return_length (next_two hl hp) (next_two hl (exchange_proper hl hp v))
    (cell_closed _ _ _) hy (cell_closed _ _ _) (mem_cell _ _ _) (mem_cell _ _ _) heY ?_
    (fun j hj hj' => hcommon j e (lost_edge (mem_inter.mp hj).1 hj') hj heX heY)
  rw [next_iff,exchange_at hl k v v he,if_pos (mem_cell _ _ _),h0]
  decide

/-- A switch that removes only the common edge at v breaks the second shortest cycle. -/
theorem Girth.exchange_one (hg : Girth g n) (hn : 3 ≤ n)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : Proper g k)
    (hy : (cell g (nextPair k) v).card ≤ n)
    (hcommon : ∀ e f, e ∈ firstPair k ∩ inside g (cell g (firstPair k) v) →
      e ∈ nextPair k ∩ inside g (cell g (nextPair k) v) →
      f ∈ firstPair k ∩ inside g (cell g (firstPair k) v) →
      f ∈ nextPair k ∩ inside g (cell g (nextPair k) v) → e = f) :
    n < (cell g (nextPair (exchange g v k)) v).card := by
  have := hg.exchange_length hl hp hy hcommon
  omega

/-- If each of the two cycles at v is shortest, the exchange makes the second longer. -/
theorem Girth.exchange_longer (hg : Girth g n) (hn : 3 ≤ n)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : Proper g k)
    (hx : (cell g (firstPair k) v).card ≤ n) (hy : (cell g (nextPair k) v).card ≤ n) :
    n < (cell g (nextPair (exchange g v k)) v).card :=
  hg.exchange_one hn hl hp hy fun _ _ => hg.common_eq (first_two hl hp) (next_two hl hp)
    (common hl hp) (cell_closed _ _ _) (cell_closed _ _ _) hx hy

#print axioms Girth.exchange_longer

end
end RailBridge.FactorSwap
