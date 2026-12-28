import ThirdCuts.Patterns
import Mathlib.Tactic

/-!
# The nine rows on six arbitrary contacts

A position on the cut consists of two disjoint triples and a common row order.
The order of the three contacts in each triple is free.
-/

namespace RailBridge.ThirdCuts
open Finset
noncomputable section

variable {E : Type} [DecidableEq E] {U V X Y Z : Finset E}
    {a b : Slot → E} {m : E → Mask}

/-- The two triples of a boundary. -/
structure Division (X Y U : Finset E) : Prop where
  left : X.card = 3
  right : Y.card = 3
  separate : Disjoint X Y
  cover : X ∪ Y = U

theorem Division.swap (h : Division X Y U) : Division Y X U :=
  ⟨h.right,h.left,h.separate.symm,(union_comm _ _).trans h.cover⟩

theorem divide (h : U.card = 6) : ∃ X Y, Division X Y U := by
  obtain ⟨X,hx,hs⟩ := exists_subset_card_eq (show 3 ≤ U.card by omega)
  have hh := union_sdiff_of_subset hx
  have hc := card_union_of_disjoint (disjoint_sdiff (s := X) (t := U))
  rw [hh] at hc
  exact ⟨X,U \ X,hs,by omega,disjoint_sdiff,hh⟩

/-- The order of three distinct contacts. -/
structure Places (a : Slot → E) (U : Finset E) : Prop where
  inj : Function.Injective a
  mem : ∀ i, a i ∈ U

omit [DecidableEq E] in
theorem places (h : U.card = 3) : ∃ a, Places a U := by
  let e : Slot ≃ ↥U := Fintype.equivOfCardEq (by rw [Fintype.card_coe,h,Fintype.card_fin])
  exact ⟨fun k => (e k).val,fun _ _ h => e.injective (Subtype.ext h),fun k => (e k).property⟩

omit [DecidableEq E] in
theorem Places.perm (ha : Places a U) (p : Equiv.Perm Slot) : Places (a ∘ p) U :=
  ⟨ha.inj.comp p.injective,fun i => ha.mem (p i)⟩

theorem Places.image (ha : Places a U) (h : U.card = 3) :
    univ.image a = U := by
  apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => ha.mem i))
  rw [card_image_of_injective _ ha.inj,card_univ,Fintype.card_fin,h]

theorem Places.onto (ha : Places a U) (h : U.card = 3) {e : E} (he : e ∈ U) :
    ∃ k, a k = e := by
  rw [← ha.image h,mem_image] at he
  exact ⟨he.choose,he.choose_spec.2⟩

theorem Places.total (ha : Places a U) (h : U.card = 3) (f : E → ℕ) :
    ∑ e ∈ U, f e = ∑ i, f (a i) := by
  rw [← ha.image h, sum_image ha.inj.injOn]

/-- The two packets agree with a state after permutations of rows and slots. -/
def Ready (m : E → Mask) (X Y : Finset E) : Prop :=
  ∃ a b, Places a X ∧ Places b Y ∧ Fits (m ∘ a) (m ∘ b)

theorem Fits.swap {x y : Packet} (h : Fits x y) : Fits y x := by
  obtain ⟨s,d,p,q,σ,hp,hq⟩ := h
  exact ⟨s,!d,q,p,σ,hq,by simpa using hp⟩

omit [DecidableEq E] in
theorem Ready.swap (h : Ready m X Y) : Ready m Y X := by
  obtain ⟨a,b,ha,hb,hf⟩ := h
  exact ⟨b,a,hb,ha,hf.swap⟩

theorem Ready.congr {n : E → Mask} (h : Ready m X Y)
    (he : ∀ e ∈ X ∪ Y, n e = m e) : Ready n X Y := by
  obtain ⟨a,b,ha,hb,hf⟩ := h
  refine ⟨a,b,ha,hb,?_⟩
  have hp : n ∘ a = m ∘ a := funext fun i => he _ (mem_union_left _ (ha.mem i))
  have hq : n ∘ b = m ∘ b := funext fun i => he _ (mem_union_right _ (hb.mem i))
  rwa [hp,hq]

theorem Ready.four_left (h : Ready m X Y) (hx : X.card = 3) {e : E} (he : e ∈ X) :
    Four (m e) := by
  obtain ⟨a,b,ha,_,s,d,p,q,σ,hp,_⟩ := h
  obtain ⟨i,rfl⟩ := ha.onto hx he
  unfold Four
  exact (Fintype.sum_equiv σ _ (fun r => (frame s d (p i) r).toNat)
    (fun r => congrArg Bool.toNat (hp i r))).trans (frame_four s d (p i))

theorem Ready.four (h : Ready m X Y) (t : Division X Y U) {e : E} (he : e ∈ U) :
    Four (m e) := by
  rw [← t.cover,mem_union] at he
  exact he.elim (h.four_left t.left) (h.swap.four_left t.right)

theorem Ready.even (h : Ready m X Y) (t : Division X Y U) (r : Row) :
    Even (∑ e ∈ U, (m e r).toNat) := by
  obtain ⟨a,b,ha,hb,s,d,p,q,σ,hp,hq⟩ := h
  rw [← t.cover,sum_union t.separate,ha.total t.left,hb.total t.right,Nat.even_iff]
  simp only [Function.comp_apply] at hp hq
  rw [Fintype.sum_equiv p _ (fun i => (frame s d i (σ r)).toNat)
    (fun i => congrArg Bool.toNat (hp i r)),
    Fintype.sum_equiv q _ (fun i => (frame s (!d) i (σ r)).toNat)
    (fun i => congrArg Bool.toNat (hq i r))]
  cases d
  · exact frame_even s (σ r)
  rw [add_comm]
  exact frame_even s (σ r)

theorem Fits.rows {x y u v : Packet} (h : Fits x y) (σ : Equiv.Perm Row)
    (ha : ∀ i r, u i r = x i (σ r)) (hb : ∀ i r, v i r = y i (σ r)) : Fits u v := by
  obtain ⟨s,d,p,q,τ,hp,hq⟩ := h
  exact ⟨s,d,p,q,σ.trans τ,fun i r => (ha i r).trans (hp i (σ r)),
    fun i r => (hb i r).trans (hq i (σ r))⟩

/-- The initial boundary has a selected contact in each row. -/
theorem start (h : Division X Y U) :
    ∃ m : E → Mask, Ready m X Y ∧ ∀ r, ∃ e ∈ U, m e r = true := by
  obtain ⟨a,ha⟩ := places h.left
  obtain ⟨b,hb⟩ := places h.right
  let m (e : E) : Mask :=
    if e ∈ X then Function.extend a (frame 11 false) (fun _ _ => false) e
    else Function.extend b (frame 11 true) (fun _ _ => false) e
  have h₁ (i) : m (a i) = frame 11 false i := by
    simp only [m,if_pos (ha.mem i),ha.inj.extend_apply]
  have h₂ (i) : m (b i) = frame 11 true i := by
    have hn : b i ∉ X := disjoint_right.mp h.separate (hb.mem i)
    simp only [m,if_neg hn,hb.inj.extend_apply]
  refine ⟨m,⟨a,b,ha,hb,11,false,Equiv.refl _,Equiv.refl _,Equiv.refl _,
    fun i r => congrFun (h₁ i) r,fun i r => congrFun (h₂ i) r⟩,fun r => ?_⟩
  obtain ⟨i,hi⟩ := start_covers r
  rw [← h.cover]
  exact ⟨a i,mem_union_left _ (ha.mem i),by rw [h₁]; exact hi⟩

end
end RailBridge.ThirdCuts
