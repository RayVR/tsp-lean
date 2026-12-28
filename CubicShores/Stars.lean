import RegularMatching
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases

/-!
# Bipartite cuts in terms of the two ends of each edge

Use the stars as vertex names. A shore gives two sets of edges, one for
each end type. Its cut consists of the edges in exactly one set.
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

variable {n : ℕ} {e f : E}

structure Stars (A : Finset E) (p : E → Finset E) (n : ℕ) : Prop where
  self : ∀ ⦃e⦄, e ∈ A → e ∈ p e
  sub : ∀ ⦃e⦄, e ∈ A → p e ⊆ A
  eq : ∀ ⦃e⦄, e ∈ A → ∀ ⦃f⦄, f ∈ p e → p f = p e
  size : ∀ ⦃e⦄, e ∈ A → (p e).card = n

structure Side (A : Finset E) (p : E → Finset E) (X : Finset E) : Prop where
  sub : X ⊆ A
  closed : ∀ ⦃e⦄, e ∈ X → p e ⊆ X

def width (X Y : Finset E) : ℕ := (X \ Y).card + (Y \ X).card

def Proper (A X Y : Finset E) : Prop :=
  (X.Nonempty ∨ Y.Nonempty) ∧ (X ≠ A ∨ Y ≠ A)

structure Cubic (A : Finset E) (p q : E → Finset E) : Prop where
  left : Stars A p 3
  right : Stars A q 3
  cut : ∀ ⦃X Y⦄, Side A p X → Side A q Y → Proper A X Y → 3 ≤ width X Y

def Colors (A : Finset E) (p : E → Finset E) (c : E → Fin n) : Prop :=
  ∀ ⦃e⦄, e ∈ A → ∀ i, ∃! f, f ∈ p e ∧ c f = i

def Tait (A : Finset E) (p q : E → Finset E) (c : E → Fin 3) : Prop :=
  Colors A p c ∧ Colors A q c

theorem Cubic.symm (h : Cubic A p q) : Cubic A q p where
  left := h.right
  right := h.left
  cut _ _ hx hy hp := by
    unfold width
    rw [add_comm]
    exact h.cut hy hx ⟨hp.1.symm,hp.2.symm⟩

omit [DecidableEq E] in
theorem Stars.restrict (h : Stars A p n) (hx : Side A p X) : Stars X p n where
  self _ he := h.self (hx.sub he)
  sub := hx.closed
  eq _ he := h.eq (hx.sub he)
  size _ he := h.size (hx.sub he)

theorem Side.compl (hx : Side A p X) (h : Stars A p n) : Side A p (A \ X) := by
  refine ⟨sdiff_subset, ?_⟩
  intro e he f hf
  obtain ⟨ha,hx'⟩ := mem_sdiff.mp he
  refine mem_sdiff.mpr ⟨h.sub ha hf, fun hfx => hx' (hx.closed hfx ?_)⟩
  rw [h.eq ha hf]
  exact h.self ha

theorem Side.inter (hx : Side A p X) (hu : Side A p U) : Side A p (X ∩ U) :=
  ⟨inter_subset_left.trans hx.sub, fun _ he => subset_inter
    (hx.closed (mem_inter.mp he).1) (hu.closed (mem_inter.mp he).2)⟩

theorem Stars.family (h : Stars A p n) {S : Finset (Finset E)} (hs : S ⊆ A.image p) :
    Side A p (S.biUnion id) ∧ (S.biUnion id).card = S.card * n := by
  have mem (s : Finset E) (hs' : s ∈ S) := mem_image.mp (hs hs')
  constructor
  · constructor
    · intro e he
      obtain ⟨s,hS,he⟩ := mem_biUnion.mp he
      obtain ⟨a,ha,rfl⟩ := mem s hS
      exact h.sub ha he
    · intro e he f hf
      obtain ⟨s,hS,he⟩ := mem_biUnion.mp he
      obtain ⟨a,ha,rfl⟩ := mem s hS
      rw [h.eq ha he] at hf
      exact mem_biUnion.mpr ⟨p a,hS,hf⟩
  · rw [card_biUnion, sum_congr rfl (g := fun _ => n) (by
      intro s hs'
      obtain ⟨a,ha,rfl⟩ := mem s hs'
      exact h.size ha), sum_const, smul_eq_mul]
    intro s hs' u hu hne
    obtain ⟨a,ha,rfl⟩ := mem s hs'
    obtain ⟨b,hb,rfl⟩ := mem u hu
    exact disjoint_left.mpr fun _ he hf => hne ((h.eq ha he).symm.trans (h.eq hb hf))

theorem Stars.total (h : Stars A p n) : A.card = (A.image p).card * n := by
  have ht : (A.image p).biUnion id = A := by
    refine Subset.antisymm (h.family (Subset.refl _)).1.sub ?_
    exact fun e he => mem_biUnion.mpr ⟨p e,mem_image_of_mem p he,h.self he⟩
  exact congrArg card ht.symm |>.trans (h.family (Subset.refl _)).2

omit [DecidableEq E] in
theorem Stars.fiber (h : Stars A p n) (he : e ∈ A) (hf : f ∈ A) :
    p f = p e ↔ f ∈ p e :=
  ⟨fun hh => hh ▸ h.self hf, fun ha => h.eq he ha⟩

theorem Stars.regular (h : Stars A p n) (i : ↥(A.image p)) :
    (univ.filter fun e : ↥A => (⟨p e,mem_image_of_mem p e.property⟩ : ↥(A.image p)) = i).card = n := by
  obtain ⟨s,hs⟩ := i
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  rw [← h.size ha]
  exact card_bij (fun e _ => e.val)
    (fun e he => (h.fiber ha e.property).mp (congrArg Subtype.val (mem_filter.mp he).2))
    (fun _ _ _ _ => Subtype.ext)
    (fun b hb => ⟨⟨b,h.sub ha hb⟩,mem_filter.mpr ⟨mem_univ _,Subtype.ext (h.eq ha hb)⟩,rfl⟩)

theorem Stars.extend {c : ↥A → Fin n} (h : Stars A p n) {d : E → Fin n}
    (hc : ∀ i : ↥(A.image p), ∀ k, ∃! e : ↥A,
      (⟨p e,mem_image_of_mem p e.property⟩ : ↥(A.image p)) = i ∧ c e = k)
    (hd : ∀ e : ↥A, d e = c e) : Colors A p d := by
  intro e he k
  obtain ⟨a,⟨ha,hk⟩,hu⟩ := hc ⟨p e,mem_image_of_mem p he⟩ k
  refine ⟨a,⟨(h.fiber he a.property).mp (congrArg Subtype.val ha),(hd a).trans hk⟩,?_⟩
  rintro f ⟨hf,hk'⟩
  let b : ↥A := ⟨f,h.sub he hf⟩
  exact congrArg Subtype.val (hu b ⟨Subtype.ext (h.eq he hf),(hd b).symm.trans hk'⟩)

theorem color (hn : 0 < n) (hp : Stars A p n) (hq : Stars A q n) :
    ∃ c : E → Fin n, Colors A p c ∧ Colors A q c := by
  obtain ⟨c,h₁,h₂⟩ := CutParityLaw.regular_coloring n _ _ hp.regular hq.regular
  let d := fun e => if h : e ∈ A then c ⟨e,h⟩ else ⟨0,hn⟩
  have hd (e : ↥A) : d e = c e := dif_pos e.property
  exact ⟨d,hp.extend h₁ hd,hq.extend h₂ hd⟩

end CubicShores
