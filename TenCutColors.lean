import TenCutPairs
import CycleMidpoint.Blocks
import RegularMatching

/-!
# Color the two edges of each prescribed pair differently

Split each vertex into the two specified pairs.
The resulting bipartite graph has degree two.
A matching gives one edge of each color in each pair.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open CycleMidpoint
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [DecidableEq E] in
private theorem prescribe (hg : Quartic g) (hw : CutBound g) (v : V) :
    ∃ t : E → Bool, (∀ a, ((star g v).filter fun e => t e = a).card = 2) ∧
      ∀ f : V → Bool, (∀ b, 8 ≤ (side f b).card) → boundary g f ≤ 10 →
      (pins g v f).card = 2 → ∃ a, pins g v f = (star g v).filter fun e => t e = a := by
  classical
  let R (f : V → Bool) := (∀ b, 8 ≤ (side f b).card) ∧ boundary g f ≤ 10 ∧
    (pins g v f).card = 2
  obtain ⟨P,hp,hpc,h⟩ : ∃ P : Finset E, P ⊆ star g v ∧ P.card = 2 ∧
      ∀ f, R f → pins g v f = P ∨ Disjoint (pins g v f) P := by
    by_cases h : ∃ f, R f
    · obtain ⟨f,hf⟩ := h
      refine ⟨pins g v f,filter_subset _ _,hf.2.2,?_⟩
      intro u hu
      by_cases hd : Disjoint (pins g v u) (pins g v f)
      · exact Or.inr hd
      obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp hd
      exact Or.inl (pairs_agree hg hw v hu.1 hf.1 hu.2.1 hf.2.1 hu.2.2 hf.2.2 he he')
    obtain ⟨P,hP,hP'⟩ := exists_subset_card_eq (show 2 ≤ (star g v).card by rw [hg.degree]; decide)
    exact ⟨P,hP,hP',fun f hf => (h ⟨f,hf⟩).elim⟩
  let t (e) := decide (e ∈ P)
  have hy : ((star g v).filter fun e => t e = true) = P := by
    simp [t,filter_mem_eq_inter,inter_eq_right.mpr hp]
  have hn : ((star g v).filter fun e => t e = false).card = 2 := by
    have he := filter_card_add_filter_neg_card_eq_card (s := star g v) (fun e => t e = true)
    rw [hy,hpc,hg.degree] at he
    simp only [Bool.not_eq_true] at he
    omega
  refine ⟨t,?_,?_⟩
  · rintro (_|_)
    · exact hn
    · rw [hy,hpc]
  intro f hf hb ht
  rcases h f ⟨hf,hb,ht⟩ with he|he
  · exact ⟨true,he.trans hy.symm⟩
  refine ⟨false,eq_of_subset_of_card_le ?_ (by omega)⟩
  exact fun e he' => mem_filter.mpr ⟨(mem_filter.mp he').1,
    decide_eq_false (disjoint_left.mp he he')⟩

variable {z : V → Bool}

private def endAt (hz : ∀ e, z (g e).1 ≠ z (g e).2) (b : Bool) (e : E) :
    {v // z v = b} :=
  if h : z (g e).1 = b then ⟨(g e).1,h⟩ else
    ⟨(g e).2,by have he := hz e; revert h he; generalize z (g e).1 = x;
                 generalize z (g e).2 = y; cases x <;> cases y <;> cases b <;> decide⟩

private def position (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (t : V → E → Bool) (b : Bool) (e : E) :=
  (endAt hz b e,t (endAt hz b e) e)

omit [Fintype V] [DecidableEq E] in
private theorem position_iff (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (t : V → E → Bool) (b : Bool) (e : E) (v : {v // z v = b}) (a : Bool) :
    position hz t b e = (v,a) ↔ e ∈ star g v.val ∧ t v.val e = a := by
  have he : endAt hz b e = v ↔ e ∈ star g v.val := by
    rw [star_iff (fun i h => hz i (congrArg z h))]
    by_cases h : z (g e).1 = b
    · have hn : (g e).2 ≠ v.val := fun k => hz e (h.trans (v.property.symm.trans (congrArg z k.symm)))
      simp [endAt,h,hn,Subtype.ext_iff]
    have hn : (g e).1 ≠ v.val := fun k => h ((congrArg z k).trans v.property)
    simp [endAt,h,hn,Subtype.ext_iff]
  rw [position,Prod.mk.injEq,← he]
  constructor <;> rintro ⟨k,h⟩ <;> exact ⟨k,by simpa only [k] using h⟩

private theorem regular_pairs (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (t : V → E → Bool) (ht : ∀ v a, ((star g v).filter fun e => t v e = a).card = 2) :
    ∃ c : E → Bool, ∀ v a b, ∃! e, e ∈ star g v ∧ t v e = a ∧ c e = b := by
  have hd (b : Bool) (p : {v // z v = b} × Bool) :
      (univ.filter fun e => position hz t b e = p).card = 2 := by
    obtain ⟨v,a⟩ := p
    rw [← ht v.val a]
    congr 1
    ext e
    simp [position_iff]
  obtain ⟨c,h₀,h₁⟩ := CutParityLaw.regular_coloring 2 _ _ (hd false) (hd true)
  have hu (b : Bool) (p : {v // z v = b} × Bool) (k : Fin 2) :
      ∃! e, position hz t b e = p ∧ c e = k := by
    cases b
    · exact h₀ _ _
    · exact h₁ _ _
  refine ⟨fun e => decide (c e = 1),?_⟩
  intro v a b
  have he (i : Fin 2) : decide (i = 1) = b ↔ i = (if b then 1 else 0) := by
    revert i b
    decide
  simpa only [he,position_iff,and_assoc] using hu (z v) (⟨v,rfl⟩,a) (if b then 1 else 0)

theorem star_degree (hl : ∀ e, (g e).1 ≠ (g e).2) (S : Finset E) (q : V → ℕ) :
    (∑ e ∈ S, (q (g e).1 + q (g e).2)) = ∑ v, (S ∩ star g v).card * q v := by
  simp_rw [edge_sum_of_star hl q]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]

/-- One pair of complementary factors meets all large cuts of size ten
that have two edges at some vertex. -/
theorem split_cuts (hg : Quartic g) (hw : CutBound g) (hz : ∀ e, z (g e).1 ≠ z (g e).2) :
    ∃ T : Bool → Finset E, (∀ e, ∃! b, e ∈ T b) ∧
      (∀ b v, (T b ∩ star g v).card = 2) ∧
      ∀ b (f : V → Bool), (∀ a, 8 ≤ (side f a).card) → boundary g f ≤ 10 →
        (∀ e ∈ T b, f (g e).1 = f (g e).2) → ∀ v, (pins g v f).card ≠ 2 := by
  choose t ht hf using prescribe hg hw
  obtain ⟨c,hc⟩ := regular_pairs hz t ht
  let T (b) := univ.filter fun e => c e = b
  refine ⟨T,fun e => ⟨c e,by simp [T],fun _ h => (mem_filter.mp h).2.symm⟩,?_,?_⟩
  · intro b v
    have he (a : Bool) : ((T b ∩ star g v).filter fun e => t v e = a).card = 1 := by
      obtain ⟨e,⟨h₁,h₂,h₃⟩,hu⟩ := hc v a b
      apply card_eq_one.mpr
      refine ⟨e,?_⟩
      ext i
      simp only [T,mem_filter,mem_univ,true_and,mem_inter,mem_singleton]
      constructor
      · exact fun h => hu i ⟨h.1.2,h.2,h.1.1⟩
      rintro rfl
      exact ⟨⟨h₃,h₁⟩,h₂⟩
    have hp := filter_card_add_filter_neg_card_eq_card (s := T b ∩ star g v)
      (fun e => t v e = true)
    simp only [Bool.not_eq_true,he] at hp
    exact hp.symm
  intro b f hs hb hT v hv
  obtain ⟨a,ha⟩ := hf v f hs hb hv
  obtain ⟨e,⟨he,h₁,h₂⟩,_⟩ := hc v a b
  have hpin : e ∈ pins g v f := ha.symm ▸ mem_filter.mpr ⟨he,h₁⟩
  exact (mem_filter.mp hpin).2 (hT e (mem_filter.mpr ⟨mem_univ _,h₂⟩))

#print axioms split_cuts

end
end RailBridge.Paired.Ten
