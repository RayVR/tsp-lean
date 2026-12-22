import Spine.Rows
import Spine.Contacts

/-!
# From the ports to even degrees at all cities
-/

namespace Spine
open Finset RailBridge TightChain
noncomputable section

open RailFold

variable {I : Type} (L : I → ℕ)

abbrev Steps := Σ i, Fin (L i)

def run (e : Steps L) : BlockCity L × BlockCity L :=
  (⟨e.1,e.2.castSucc⟩, ⟨e.1,e.2.succ⟩)

def contact (e : Contact I) : BlockCity L × BlockCity L := (tip L e.1, tip L e.2)

def graph (Q P : I → Contact I) : I ⊕ I ⊕ Steps L → BlockCity L × BlockCity L :=
  pack (contact L ∘ Q) (contact L ∘ P) (run L)

/-- On one copy of a path, the internal labels cancel in pairs. -/
theorem internal {n : ℕ} (f : Fin (n+1) → ZMod 2) :
    ∑ j : Fin n, (f j.castSucc + f j.succ) = f 0 + f (Fin.last n) := by
  rw [sum_add_distrib]
  have h : ∀ a b c d : ZMod 2, a + d = b + c → a + c = b + d := by decide
  exact h _ _ _ _ ((Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f))

variable [Fintype I] (Q P : I → Contact I) (U W : I → ℕ)

/-- An additive parity test splits across the ports. -/
theorem linear (z : (I × Bool → ZMod 2) → ZMod 2) (ha : ∀ f g, z (f+g) = z f + z g)
    (f : I → I × Bool → ZMod 2) :
    z (∑ i, f i) = ∑ i, z (f i) := by
  let t := AddMonoidHom.mk' z ha
  exact map_sum t f univ

omit [Fintype I] in
theorem scale (z : (I × Bool → ZMod 2) → ZMod 2) (ha : ∀ f g, z (f+g) = z f + z g)
    (a : ZMod 2) (f : I × Bool → ZMod 2) :
    z (fun p => f p * a) = z f * a := by
  have hz : z 0 = 0 := map_zero (AddMonoidHom.mk' z ha)
  rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) a with rfl|rfl
  · simp only [mul_zero]
    exact hz
  · simp

variable [LinearOrder I]

def copies (i : I) : ℕ := if output Q P U W (hit (i,true)) = 0 then 2 else 1

def usage : I ⊕ I ⊕ Steps L → ℕ := pack U W (fun e => copies Q P U W e.1)

/-- A label of the two ports is the sum of a block label and a correction at the last port. -/
theorem external (z : (I × Bool → ZMod 2) → ZMod 2) (ha : ∀ f g, z (f+g) = z f + z g)
    (h : ∀ f, z (onBlocks f) = 0) (g : I × Bool → ZMod 2) :
    z g = ∑ i, z (hit (i,true)) * (g (i,false) + g (i,true)) := by
  let a i := g (i,false) + g (i,true)
  have he : g = onBlocks (fun i => g (i,false)) +
      ∑ i, (fun p => hit (i,true) p * a i) := by
    funext ⟨j,b⟩
    have hz : ∀ x y : ZMod 2, x + (x + y) = y := by decide
    cases b <;> simp [a,onBlocks,Finset.sum_apply,hit,ite_mul,hz]
  conv => lhs; rw [he,ha,h,zero_add,linear z ha]
  exact sum_congr rfl fun i _ => scale z ha _ _

theorem even (h : ∀ f, output Q P U W (onBlocks f) = 0) (f : BlockCity L → ZMod 2) :
    ∑ e, (usage L Q P U W e : ZMod 2) *
      (f (graph L Q P e).1 + f (graph L Q P e).2) = 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc]
  change output Q P U W (f ∘ tip L) +
    ∑ e : Steps L, (copies Q P U W e.1 : ZMod 2) * (f (run L e).1 + f (run L e).2) = 0
  rw [external _ (output_add Q P U W) h,Fintype.sum_sigma,← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  dsimp only
  rw [← mul_sum]
  let g (j : Fin (L i+1)) := f ⟨i,j⟩
  change _ + (copies Q P U W i : ZMod 2) * (∑ j : Fin (L i), (g j.castSucc + g j.succ)) = 0
  rw [internal]
  change _ * (g 0 + g (Fin.last _)) + _ = 0
  have hz : ∀ x y : ZMod 2, x * y + ((if x = 0 then 2 else 1 : ℕ) : ZMod 2) * y = 0 :=
    by decide
  exact hz _ _

variable [OrderBot I] [OrderTop I]

/-- Each block before the last supplies a forward edge on each row.
All edges of each path have positive load. -/
theorem walk {U W : Fin 3 → I → ℕ} {k : I} (h : Rows Q P U W k)
    (hq : ∀ j, (Q j).1.1 < (Q j).2.1) (hp : ∀ j, (P j).1.1 < (P j).2.1)
    (hs : ∀ j, (Q j).1.1 = src j) (hu : ∀ j, (P j).1.1 = src j)
    (hk : ∀ i, i ≠ ⊤ → ∃ j, j ≠ k ∧ src j = i) (r : Fin 3) :
    Row (graph L Q P) (usage L Q P (U r) (W r)) := by
  refine ⟨even L Q P (U r) (W r) (h.parity r),?_⟩
  intro f hf
  let a (i : I) := f ⟨i,0⟩
  have hl (i) (t : Fin (L i+1)) : f ⟨i,t⟩ = a i := by
    induction t using Fin.induction with
    | zero => rfl
    | succ t ht =>
      have hc : 0 < copies Q P (U r) (W r) i := by
        unfold copies
        split <;> decide
      exact (hf (.inr (.inr ⟨i,t⟩)) hc).symm.trans ht
  have ht (p) : f (tip L p) = a p.1 := hl _ _
  have hstep (i) (hi : i ≠ ⊤) : ∃ j, i < j ∧ a i = a j := by
    obtain ⟨j,hj,rfl⟩ := hk i hi
    have hc (z : Contact I) (he : z.1.1 = src j) (hz : z.1.1 < z.2.1)
        (ha : f (tip L z.1) = f (tip L z.2)) : ∃ w, src j < w ∧ a (src j) = a w :=
      ⟨z.2.1,he ▸ hz, by rw [← he,← ht,← ht,ha]⟩
    have hn := h.supply r j hj
    by_cases hh : 0 < U r j
    · exact hc (Q j) (hs j) (hq j) (hf (.inl j) hh)
    · have hw : 0 < W r j := by omega
      exact hc (P j) (hu j) (hp j) (hf (.inr (.inl j)) hw)
  rintro ⟨i,t⟩ ⟨k,s⟩
  rw [hl,hl,forward a hstep i k]

#print axioms walk

end
end Spine
