import FramePatch
import PetersenBlocks

/-!
# Paths in a three-port piece

One integer contains nineteen color bits and a four-bit distance for each edge.
A step uses an incident edge of the same color with a smaller distance.
The last edge touches the first active port.
-/
namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.PairRank RailBridge.Branch

def placeBit : Link → ℕ
  | .inl (j,b) => j.val + 3 * b.toNat
  | .inr k => k.val + 6

def tone (a : ℕ) (e : Link) : Bool := a.testBit (placeBit e)

def height (a : ℕ) (e : Link) : ℕ := (a >>> (19 + 4 * placeBit e)) % 16

def meet (e f : Link) : Prop :=
  (piece e).1 = (piece f).1 ∨ (piece e).1 = (piece f).2 ∨
  (piece e).2 = (piece f).1 ∨ (piece e).2 = (piece f).2

def traces (a : ℕ) (r : Point) : Prop :=
  ∀ e, (piece e).1 = r ∨ ∃ f, height a f < height a e ∧ tone a f = tone a e ∧ meet e f

theorem traces.paths {a : ℕ} {r : Point} (h : traces a r) (c : Bool)
    (z : Point → Bool) (hz : Flat piece (color (tone a) c) z) (v : Point)
    (hv : ∃ e ∈ star piece v, tone a e = c) : z v = z r := by
  have aux (n : ℕ) : ∀ e, height a e < n → tone a e = c →
      z (piece e).1 = z r ∧ z (piece e).2 = z r := by
    induction n with
    | zero => intro e he; omega
    | succ n ih =>
      intro e he hc
      have heq := hz e (mem_filter.mpr ⟨mem_univ _,hc⟩)
      suffices h₁ : z (piece e).1 = z r from ⟨h₁,heq.symm.trans h₁⟩
      rcases h e with hr | ⟨f,hlt,ht,hf⟩
      · rw [hr]
      obtain ⟨h₁,h₂⟩ := ih f (by omega) (ht.trans hc)
      rcases hf with h|h|h|h
      · exact (congrArg z h).trans h₁
      · exact (congrArg z h).trans h₂
      · exact heq.trans ((congrArg z h).trans h₁)
      · exact heq.trans ((congrArg z h).trans h₂)
  obtain ⟨e,he,ht⟩ := hv
  obtain ⟨h₁,h₂⟩ := aux _ e (Nat.lt_succ_self _) ht
  by_cases hx : (piece e).1 = v
  · exact hx ▸ h₁
  have hy : (piece e).2 = v := by simpa [Paired.star,hx] using he
  exact hy ▸ h₂

/-- Order the four edges of each internal star. -/
def links : Fin 8 → Fin 4 → Link :=
  ![![.inr 0,.inr 1,.inr 2,.inl (0,false)],
    ![.inr 3,.inr 4,.inr 5,.inl (1,false)],
    ![.inr 6,.inr 7,.inr 8,.inl (2,false)],
    ![.inr 9,.inr 10,.inr 11,.inr 12],
    ![.inr 3,.inr 6,.inr 9,.inl (0,true)],
    ![.inr 0,.inr 7,.inr 10,.inl (1,true)],
    ![.inr 1,.inr 4,.inr 11,.inl (2,true)],
    ![.inr 2,.inr 5,.inr 8,.inr 12]]

theorem links_star : ∀ i, univ.image (links i) = star piece (.inr i) ∧
    Function.Injective (links i) := by
  unfold Function.Injective
  decide +kernel

def localOK (m : Menu) (a : ℕ) : Prop :=
  (∀ j v, tone a (.inl (j,v)) = socketBit m j v) ∧
  (∀ i, Even (∑ j, (tone a (links i j)).toNat)) ∧
  traces a (.inl (m.1+1))

def entry (m : Menu) : Fin 12 :=
  ⟨m.1.val * 4 + m.2.1.toNat * 2 + m.2.2.toNat,by
    rcases m with ⟨p,(_|_),(_|_)⟩ <;> simp <;> omega⟩

#print axioms traces.paths
#print axioms links_star
end Petersen.Blocks
