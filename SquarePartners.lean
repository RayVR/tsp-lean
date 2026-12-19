import SquareCorners

/-!
# Classes of squares on tight cuts

Two tight cuts can have one common square and different second squares.
Their symmetric difference gives a tight cut through the two other squares.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {V I : Type} {v : I × Bool × Bool → V} {x : V → V → ℝ}

theorem Along.nonconstant {f : V → Bool} {i : I} {d : Bool} (hi : Along (view v f i) d) :
    PathSubtour.Nonconstant f := by
  refine ⟨v (i,false,false),v (i,true,true),?_⟩
  change view v f i (false,false) ≠ view v f i (true,true)
  obtain ⟨r,hr⟩ := hi
  cases d <;> cases r <;> simp [hr,axis]

private theorem xor_keep {f g : V → Bool} {i : I} {d : Bool}
    (h : Along (view v f i) d) (hc : ∀ p q, view v g i p = view v g i q) :
    Along (view v (fun a => f a ^^ g a) i) d := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t ^^ view v g i (false,false), fun p => ?_⟩
  change (view v f i p ^^ view v g i p) = _
  rw [ht, hc p (false,false), Bool.xor_assoc]

private theorem xor_same {f g : V → Bool} {i : I} {d : Bool}
    (h : Along (view v f i) d) (hc : Along (view v g i) d) :
    share (view v (fun a => f a ^^ g a) i) = 0 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs⟩ := hc
  have hz (p) : view v (fun a => f a ^^ g a) i p = (t ^^ s) := by
    change (view v f i p ^^ view v g i p) = _
    rw [ht, hs]
    cases axis d p <;> cases t <;> cases s <;> rfl
  simp [share,fee,hz]

variable [Fintype V]

theorem Pair.swap {i j : I} {d e : Bool} (hp : Pair v x i j d e) : Pair v x j i e d := by
  obtain ⟨hn,f,hf,hi,hj⟩ := hp
  exact ⟨hn.symm,f,hf,hj,hi⟩

theorem Partner.swap {i j : I} (hp : Partner v x i j) : Partner v x j i := by
  obtain ⟨d,e,h⟩ := hp
  exact ⟨e,d,h.swap⟩

theorem Partner.ne {i j : I} (hp : Partner v x i j) : i ≠ j := by
  obtain ⟨_,_,h⟩ := hp
  exact h.1

/-- Each square has two distinct partners. -/
def TwoPartners (v : I × Bool × Bool → V) (x : V → V → ℝ) : Prop :=
  ∀ i, ∃ j k, j ≠ k ∧ Partner v x i j ∧ Partner v x i k

variable [DecidableEq V] [DecidableEq I]

theorem Frame.xor_pair (h : Frame v x) {i j k : I} {d e r : Bool}
    (hjk : j ≠ k) (hp : Pair v x i j d e) (hq : Pair v x i k d r) :
    Pair v x j k e r := by
  obtain ⟨hij,f,hf,hi,hj⟩ := hp
  obtain ⟨hik,g,hg,hgi,hk⟩ := hq
  let a := fun p => f p ^^ g p
  have ha : Along (view v a j) e :=
    xor_keep hj (h.constant_of_pair hik hg hgi hk hij.symm hjk)
  have hb : Along (view v a k) r := by
    rw [show a = (fun p => g p ^^ f p) by funext p; exact Bool.xor_comm _ _]
    exact xor_keep hk (h.constant_of_pair hij hf hi hj hik.symm hjk.symm)
  refine ⟨hjk,a,le_antisymm ?_ (h.price_ge ha.nonconstant),ha,hb⟩
  let c := fun p q => fee f p q + fee g p q - fee a p q
  have hs (p q) : c p q = c q p := by simp only [c,fee_symm _ p q]
  have hn (p q) : 0 ≤ c p q := by
    cases h1 : f p <;> cases h2 : f q <;> cases h3 : g p <;> cases h4 : g q <;>
      norm_num [c,a,fee,h1,h2,h3,h4]
  have hl := h.squares_le {i} c hs hn
  have ho : objective c x = price x f + price x g - price x a := by
    simp only [c,price,objective,fee,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
    ring
  have hr : part v c i = share (view v f i) + share (view v g i) - share (view v a i) := by
    simp only [← part_fee,part,c,sum_sub_distrib,sum_add_distrib]
    ring
  rw [sum_singleton, ho, hr, hi.share_eq, hgi.share_eq, hf, hg, show
      share (view v a i) = 0 from xor_same hi hgi] at hl
  linarith

theorem Frame.partner_trans (h : Frame v x) {i j k : I}
    (hik : i ≠ k) (hp : Partner v x i j) (hq : Partner v x j k) : Partner v x i k := by
  obtain ⟨d,e,he⟩ := hp
  obtain ⟨a,b,hb⟩ := hq
  have := h.axis_agreement hik he.swap hb
  subst a
  exact ⟨d,b,h.xor_pair hik he.swap hb⟩

/-- The axis of each square works for each partner in its class. -/
theorem Frame.common_axes (h : Frame v x) (ht : TwoPartners v x) :
    ∃ a : I → Bool, ∀ i j d e, Pair v x i j d e → d = a i ∧ e = a j := by
  choose j k hk hp hq using ht
  choose d e he using hp
  choose r s hs using hq
  have ha (i l u w) (hw : Pair v x i l u w) : u = d i := by
    by_cases hne : j i = l
    · subst l
      exact (h.axis_agreement (hk i) hw (hs i)).symm.trans
        (h.axis_agreement (hk i) (he i) (hs i))
    exact h.axis_agreement hne (he i) hw
  exact ⟨d,fun i l u w hw => ⟨ha i l u w hw,ha l i w u hw.swap⟩⟩

theorem Frame.triangles (h : Frame v x) (ht : TwoPartners v x) :
    ∀ i, ∃ j k d e r, Pair v x i j d e ∧ Pair v x j k e r ∧ Pair v x k i r d := by
  intro i
  obtain ⟨j,k,hjk,⟨d,e,hp⟩,⟨a,b,hq⟩⟩ := ht i
  have := h.axis_agreement hjk hp hq
  subst a
  exact ⟨j,k,d,e,b,hp,h.xor_pair hjk hp hq,hq.swap⟩

#print axioms Frame.partner_trans
#print axioms Frame.common_axes
#print axioms Frame.triangles

end
end SquareAxes
