import Graft.Connected

/-!
# Internal parity with two contacts from the opposite side

Use the second choices to adjust the missed ports.
The first choices then adjust the parities of the blocks.
-/

namespace Graft.Layout
open Finset Spine RailBridge
open scoped Classical
noncomputable section

variable {I E : Type} [LinearOrder I] {D : Layout I E} {s : Bool} {X : Finset E}

variable {P : Equiv.Perm E} {Y : Finset E}

def internalSet (D : Layout I E) (s : Bool) (X : Finset E) : Finset E :=
  X.filter (D.inside s)

def line (D : Layout I E) (e : E) : Contact I := (D.a e,D.b e)

theorem test_hit (D : Layout I E) (p : I × Bool) (e : E) :
    D.test (hit p) e = if D.port p e then 1 else 0 := by
  have hne : D.a e ≠ D.b e := fun h => (D.lt e).ne (congrArg Prod.fst h)
  by_cases ha : D.a e = p
  · have hb : D.b e ≠ p := fun hb => hne (ha.trans hb.symm)
    simp [test,hit,port,ha,Ne.symm hb]
  by_cases hb : D.b e = p
  · simp [test,hit,port,hb,Ne.symm ha]
  simp [test,hit,port,ha,hb,Ne.symm ha,Ne.symm hb]

/-- At a missed port the outward contact from the second choice can change the parity. -/
def Spare (D : Layout I E) (s : Bool) (X : Finset E) (P : Equiv.Perm E) : Prop :=
  ∀ i, D.side i = s → ¬ D.last i → ∃ e ∈ X, D.out i e ∧
    ∀ d ∈ X, D.inc i d → d ≠ e → ¬ D.port (D.a (P e)) d

lemma Pick.witness (hx : D.Pick s X) (ha : D.Along P) (hp : D.Spare s X P)
    {i : I} (hi : D.side i = s) :
    ∃ b, (∑ e ∈ X, D.test (hit (i,b)) e) = 1 ∨
      (∀ e ∈ X, D.test (hit (i,b)) e = 0) ∧
        ∃ e ∈ D.internalSet s X, D.a (P e) = (i,b) := by
  by_cases hl : D.last i
  · refine ⟨true,Or.inl ?_⟩
    have hcard : (X.filter (D.port (i,true))).card = 1 := by
      rw [show D.port (i,true) = D.slot i true from funext (fun _ => by simp [slot,hl])]
      exact hx.one i hi true
    simp_rw [test_hit]
    rw [← sum_filter,sum_const,hcard,one_smul]
  obtain ⟨e,he,ho,hd⟩ := hp _ hi hl
  let b := (D.a (P e)).2
  have heq : D.a (P e) = (i,b) := Prod.ext ((ha.first _).trans ho.1) rfl
  have hzero (d) (h : d ∈ X) (hne : d ≠ e) : D.test (hit (i,b)) d = 0 := by
    rw [test_hit,if_neg]
    intro hc
    have hinc : D.inc i d := hc.imp (congrArg Prod.fst) (congrArg Prod.fst)
    apply hd d h hinc hne
    rwa [heq]
  refine ⟨b,?_⟩
  by_cases hh : D.port (i,b) e
  · left
    rw [sum_eq_single_of_mem e he hzero,test_hit,if_pos hh]
  right
  refine ⟨fun d hd' => ?_,e,
    mem_filter.mpr ⟨he,show D.inside s e from ⟨by rw [ho.1,hi],ho.2.1.symm.trans hi⟩⟩,heq⟩
  rcases eq_or_ne d e with rfl | hne
  · rw [test_hit,if_neg hh]
  exact hzero d hd' hne

theorem adjust_ports (D : Layout I E) (s : Bool) (X Y : Finset E) (P : Equiv.Perm E) :
    ∃ F : Finset E, F ⊆ D.internalSet s X ∧
      ∀ p, (∃ e ∈ D.internalSet s X, D.a (P e) = p) →
        (∑ e ∈ F, D.test (hit p) (P e)) + (∑ e ∈ Y, D.test (hit p) e) = 1 := by
  let S := (D.internalSet s X).image (fun e => D.a (P e))
  let z (p : I × Bool) := 1 - ∑ e ∈ Y, D.test (hit p) e
  obtain ⟨F,hf,hh⟩ := correct_ports (D.line ∘ P) (D.internalSet s X) z S
    (fun j => D.lt (P j)) (fun _ h => mem_image.mp h)
  exact ⟨F,hf,fun p h => eq_sub_iff_add_eq.mp (hh p (mem_image.mpr h))⟩

variable [Fintype I]

omit [Fintype I] in
theorem Along.inside (h : D.Along P) {e : E} (he : D.inside s e) :
    D.inside s (P e) :=
  ⟨(congrArg D.side (h.first e)).trans he.1,(h.second e).1.trans he.2⟩

/-- The two external contacts chosen by the opposite side have even total count here. -/
lemma Pick.opposite (hy : D.Pick (!s) Y) :
    ∑ e ∈ Y, D.test (onBlocks (fun i => if D.side i = s then 1 else 0)) e = 0 := by
  let f (i : I) : ZMod 2 := if D.side i = s then 0 else 1
  have he (e) : D.test (onBlocks (fun i => if D.side i = s then 1 else 0)) e =
      D.test (onBlocks f) e := by
    simp only [test,onBlocks,f]
    split_ifs <;> decide
  simp_rw [he]
  exact hy.even_on f fun i h => by
    have h' : D.side i = s := by revert h; cases D.side i <;> cases s <;> decide
    simp [f,h']

/-- Use a subset of the first internal contacts to give the requested block parity. -/
theorem Pick.adjust_blocks (hx : D.Pick s X) (hy : D.Pick (!s) Y) (p : D.Along P)
    {F : Finset E} (hF : F ⊆ D.internalSet s X) :
    ∃ J ⊆ D.internalSet s X, ∀ i, D.side i = s →
      (∑ e ∈ J, D.test (onBlocks (mark i)) e) =
      (∑ e ∈ F, D.test (onBlocks (mark i)) (P e)) + ∑ e ∈ Y, D.test (onBlocks (mark i)) e := by
  let V := {i : I // D.side i = s}
  let T := D.internalSet s X
  have ht {e} (he : e ∈ T) : D.inside s e := (mem_filter.mp he).2
  let g (e : T) : V × V :=
    (⟨(D.a e.val).1,(ht e.property).1⟩,⟨(D.b e.val).1,(ht e.property).2⟩)
  let ext {A : Type} (z : A) (f : V → A) (i : I) := if h : D.side i = s then f ⟨i,h⟩ else z
  have hc (f : V → Bool) (hf : ∀ e, f (g e).1 = f (g e).2) (u v : V) : f u = f v := by
    have h := hx.connected p (ext false f) (by
      intro e he hsi
      left
      simpa [ext,hsi.1,hsi.2,g] using hf ⟨e,mem_filter.mpr ⟨he,hsi⟩⟩)
      u.val v.val u.property v.property
    simpa [ext,u.property,v.property] using h
  let L (f : V → ZMod 2) := (∑ e ∈ F, D.test (onBlocks (ext 0 f)) (P e)) +
    ∑ e ∈ Y, D.test (onBlocks (ext 0 f)) e
  have ha (f k) : L (f+k) = L f + L k := by
    have he (e) : D.test (onBlocks (ext 0 (f+k))) e = D.test (onBlocks (ext 0 f)) e +
        D.test (onBlocks (ext 0 k)) e := by
      unfold test onBlocks ext
      split_ifs <;> simp [Pi.add_apply]
      abel
    simp only [L,he,sum_add_distrib]
    abel
  have h1 : L (fun _ => 1) = 0 := by
    have he : ext (0 : ZMod 2) (fun _ => 1) =
        (fun i => if D.side i = s then 1 else 0) := by funext; simp [ext]
    unfold L
    rw [he,hy.opposite,add_zero]
    refine sum_eq_zero fun e h => ?_
    have hi := p.inside (ht (hF h))
    simp [test,onBlocks,hi.1,hi.2,show (1 : ZMod 2) + 1 = 0 by decide]
  obtain ⟨K,hk⟩ := subset_parity_exists g hc L ha h1
  refine ⟨K.image Subtype.val,fun e h => ?_,?_⟩
  · obtain ⟨d,_,rfl⟩ := mem_image.mp h
    exact d.property
  intro i hi
  let u (v : V) := mark i v.val
  have hm : ext (0 : ZMod 2) u = mark i := by
    funext j
    by_cases hj : D.side j = s
    · simp [ext,hj,u]
    have ne : i ≠ j := fun h => hj (h ▸ hi)
    simp [ext,hj,mark,ne]
  have hh := hk u
  unfold L at hh
  rw [hm] at hh
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)]
  exact hh

#print axioms Pick.adjust_blocks

end
end Graft.Layout
