import PartCounts
import StarPrices

/-!
# The six pairs of four perfect matchings

The four colors at each vertex must be distinct. Each of the three
divisions into two pairs gives an even state. Each vertex has
three different splits.
-/

namespace RailBridge.PairRank
open Finset Paired
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq V] {g : E → V × V} {k : E → Fin 4}

/-- The order of the four incident edges agrees with the colors. -/
def Proper [DecidableEq E] (g : E → V × V) (k : E → Fin 4) : Prop :=
  ∀ v, ∃ a : Fin 4 → E, Function.Injective a ∧ univ.image a = star g v ∧
    ∀ i, k (a i) = i

def edges (k : E → Fin 4) (i : Fin 4) : Finset E :=
  univ.filter fun e => k e = i

def cut (k : E → Fin 4) (j : Fin 3) (e : E) : Bool := pattern j.succ (k e)

theorem Proper.parity [DecidableEq E] (h : Proper g k) (j : Fin 3) :
    Parity g (cut k j) := by
  intro v
  obtain ⟨a,ha,hs,hk⟩ := h v
  rw [← hs,sum_image ha.injOn]
  simp only [cut,hk]
  exact pattern_even _

theorem Proper.split [DecidableEq E] (h : Proper g k) (v : V)
    {F : (E → Bool) → ℝ} (hf : StarPrice (star g v) F) :
    ∑ j, F (cut k j) ≤ 0 := by
  obtain ⟨a,ha,hs,hk⟩ := h v
  obtain ⟨z,hz,he⟩ := hf.read ha hs
  have heq (j : Fin 3) : F (cut k j) = z j.succ := by
    rw [he _ (h.parity j v),show cut k j ∘ a = pattern j.succ from
      funext fun i => by simp [cut,hk],pattern_state]
  simp_rw [heq]
  rw [Fin.sum_univ_three]
  exact hz.1

theorem Proper.star [DecidableEq E] (h : Proper g k) (v : V) (i : Fin 4) :
    (edges k i ∩ Paired.star g v).card = 1 := by
  obtain ⟨a,ha,hs,hk⟩ := h v
  have hset : edges k i ∩ Paired.star g v = {a i} := by
    ext e
    rw [mem_inter,← hs,mem_image,mem_singleton]
    constructor
    · rintro ⟨he,j,_,rfl⟩
      have hj : j = i := (hk j).symm.trans (mem_filter.mp he).2
      rw [hj]
    · rintro rfl
      exact ⟨mem_filter.mpr ⟨mem_univ _,hk i⟩,i,mem_univ _,rfl⟩
  rw [hset,card_singleton]

variable [Fintype V] [DecidableEq E]

theorem Proper.label_sum (h : Proper g k) (i : Fin 4) (f : V → ZMod 2) :
    ∑ v, f v = ∑ e ∈ edges k i, (f (g e).1 + f (g e).2) := by
  simp_rw [edge_sum_star]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter]
  have hs : (edges k i).filter (fun e =>
      decide ((g e).1 = v) ≠ decide ((g e).2 = v)) = edges k i ∩ Paired.star g v := by
    ext
    simp [Paired.star]
  rw [hs,sum_const,h.star,one_smul]

theorem Proper.even (h : Proper g k) (i : Fin 4) : EvenParts g (edges k i) := by
  intro f hf
  rw [h.label_sum i]
  apply sum_eq_zero
  intro e he
  rw [hf e he]
  exact (show ∀ z : ZMod 2, z + z = 0 by decide) _

/-- Each union of three colors connects the vertices. -/
def Triples (g : E → V × V) (k : E → Fin 4) : Prop :=
  ∀ i, Connected g (univ.filter fun e => k e ≠ i)

#print axioms Proper.even
#print axioms Proper.split
end
end RailBridge.PairRank
