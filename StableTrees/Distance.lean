import FactorBridges.Connectors

/-!
# Disjoint neighborhoods of edges

The radius counts steps in the line graph. Each step has at most eight choices.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

open Uniform Paired CycleMidpoint
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r K L : ℕ} {e f : E} {A S : Finset E} {U W : Finset V}

def near (g : E → V × V) (e : E) := star g (g e).1 ∪ star g (g e).2

def ball (g : E → V × V) : ℕ → E → Finset E
  | 0, e => {e}
  | r+1, e => (ball g r e).biUnion (near g)

def zone (g : E → V × V) (r : ℕ) (e : E) := vertices g (ball g r e)

theorem near_iff (hl : ∀ e, (g e).1 ≠ (g e).2) :
    f ∈ near g e ↔ ∃ u, e ∈ star g u ∧ f ∈ star g u := by
  simp only [near,mem_union,star_iff hl]
  constructor
  · rintro (h|h)
    · exact ⟨_,Or.inl rfl,h⟩
    exact ⟨_,Or.inr rfl,h⟩
  rintro ⟨_,(rfl|rfl),h⟩
  · exact .inl h
  · exact .inr h

theorem next (h : e ∈ ball g i f) {a : E} (ha : a ∈ near g e) : a ∈ ball g (i+1) f := by
  exact mem_biUnion.mpr ⟨e,h,ha⟩

theorem add (he : e ∈ ball g i f) {a : E} (ha : a ∈ ball g j e) : a ∈ ball g (i+j) f := by
  induction j generalizing a with
  | zero => simpa [show a = e by simpa [ball] using ha] using he
  | succ j ih =>
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp ha
    exact next (ih hb) h

theorem reverse (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h : e ∈ ball g i f) : f ∈ ball g i e := by
  induction i generalizing e with
  | zero => simpa [ball,eq_comm] using h
  | succ i ih =>
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp h
    obtain ⟨v,hv,he⟩ := (near_iff hl).mp h
    rw [add_comm i]
    exact add (next (show e ∈ ball g 0 e by simp [ball])
      ((near_iff hl).mpr ⟨v,he,hv⟩)) (ih hb)

theorem nested (hl : ∀ e, (g e).1 ≠ (g e).2) (h : i ≤ j) :
    ball g i e ⊆ ball g j e := by
  intro f hf
  induction h with
  | refl => exact hf
  | step _ ih => exact next ih (mem_union_left _ (star_left hl f))

theorem center (hl : ∀ e, (g e).1 ≠ (g e).2) (r : ℕ) (e : E) : e ∈ ball g r e :=
  nested hl (Nat.zero_le _) (by simp [ball])

theorem volume (hg : Quartic g) (e : E) (r : ℕ) : (ball g r e).card ≤ 8^r := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    rw [ball,pow_succ]
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 8) (fun f _ => ?_)).trans ?_)
    · unfold near
      exact (card_union_le _ _).trans (by rw [hg.degree,hg.degree])
    simpa using Nat.mul_le_mul_right 8 ih

def Apart (g : E → V × V) (r : ℕ) (S : Finset E) :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint (zone g r e) (zone g r f)

theorem common (hl : ∀ e, (g e).1 ≠ (g e).2)
    {v : V} (ha : v ∈ zone g r e) (hb : v ∈ zone g r f) :
    f ∈ ball g (r+1+r) e := by
  obtain ⟨a,ha⟩ := (vertex_iff hl).mp ha
  obtain ⟨b,hb⟩ := (vertex_iff hl).mp hb
  obtain ⟨ha,ha'⟩ := mem_inter.mp ha
  obtain ⟨hb,hb'⟩ := mem_inter.mp hb
  exact add (next ha ((near_iff hl).mpr ⟨v,ha',hb'⟩)) (reverse hl hb)

theorem reach (hl : ∀ e, (g e).1 ≠ (g e).2) {v : V}
    (hv : v ∈ zone g r e) (hf : f ∈ star g v) : f ∈ ball g (r+1) e := by
  obtain ⟨a,ha⟩ := (vertex_iff hl).mp hv
  exact next (mem_inter.mp ha).1 ((near_iff hl).mpr ⟨v,(mem_inter.mp ha).2,hf⟩)

theorem meet_zone (hl : ∀ e, (g e).1 ≠ (g e).2) {v : V}
    (h : e ∈ star g v) (r : ℕ) : v ∈ zone g r e :=
  (vertex_iff hl).mpr ⟨e,mem_inter.mpr ⟨center hl r e,h⟩⟩


end
end RailBridge.StableTrees
