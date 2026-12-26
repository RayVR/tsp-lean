import CapWordAverage
import JointRankLaw

/-!
# The simultaneous partition bound for short words

Combine all row partitions into a single tuple of labels. A side
between different tuples must be paid. The cut condition on tuples
turns the deficit bound into a bound in terms of paid sides.
-/

namespace RailBridge.CapWord

open Finset
noncomputable section

local notation "𝔽" => ZMod 2

variable {V I J L A : Type} {U : Word I V} {W : Word J V}
    {X : L → I → Bool} {Y : L → J → Bool}

/-- The sides of the two words retain their separate indices. -/
def ends (U : Word I V) (W : Word J V) : I ⊕ J → V × V
  | .inl i => (U.pos i, U.pos (U.next i))
  | .inr j => (W.pos j, W.pos (W.next j))

def fold (U : Word I V) (q : V → A) : Word I A :=
  ⟨q ∘ U.pos,U.next,U.cyclic⟩

variable [Fintype I] [Fintype J] [Fintype V] [DecidableEq V]

theorem Cuts.connected (h : Cuts U W) : Connected (ends U W) univ := by
  intro f hf v w
  by_contra hn
  let S := univ.filter fun a => f a = f v
  have hc := h S ⟨v,by simp [S]⟩ ⟨w,by simp [S,Ne.symm hn]⟩
  have ha (i : I) := hf (.inl i) (mem_univ _)
  have hb (j : J) := hf (.inr j) (mem_univ _)
  simp only [ends] at ha hb
  have hu : exits U S = 0 := by
    refine sum_eq_zero (fun i _ => ?_)
    simp [S,ha i]
  have hw : exits W S = 0 := by
    refine sum_eq_zero (fun j _ => ?_)
    simp [S,hb j]
  omega

theorem Cuts.fold [DecidableEq A] (h : Cuts U W) {q : V → A} (hq : Function.Surjective q) :
    Cuts (CapWord.fold U q) (CapWord.fold W q) := by
  rintro S ⟨v,hv⟩ ⟨w,hw⟩
  obtain ⟨a,rfl⟩ := hq v
  obtain ⟨b,rfl⟩ := hq w
  have hh := h (univ.filter (fun u => q u ∈ S)) ⟨a,by simp [hv]⟩ ⟨b,by simp [hw]⟩
  simpa [exits,CapWord.fold] using hh

theorem sum_exits (U : Word I V) :
    ∑ v, exits U {v} = ∑ i, if U.pos i ≠ U.pos (U.next i) then 1 else 0 := by
  unfold exits
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (U.pos i)]
  · simp [ne_comm]
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

theorem Cuts.count [Nontrivial V] (h : Cuts U W) :
    2 * Fintype.card V ≤ ∑ e, if (ends U W e).1 ≠ (ends U W e).2 then 1 else 0 := by
  have he : (∑ _ : V, 2) ≤ ∑ v, (exits U {v} + exits W {v}) := by
    refine sum_le_sum fun v _ => ?_
    obtain ⟨w,hw⟩ := exists_ne v
    exact h {v} (singleton_nonempty _) ⟨w,by simpa⟩
  rw [sum_add_distrib,sum_exits,sum_exits,sum_const,card_univ,smul_eq_mul,Nat.mul_comm] at he
  rw [Fintype.sum_sum_type]
  exact he

variable [Fintype L]

/-- A single refinement of a family of partitions.
The new labels store the tuple of all partition values. -/
private theorem refine_labels {T : Type} [Fintype T] [Nonempty V] (g : T → V → V) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (q : V → A) (f : T → A → A),
      Function.Surjective q ∧ (∀ a b, (∀ r, g r a = g r b) → q a = q b) ∧
      (∀ r a b, g r a = g r b → f r (q a) = f r (q b)) ∧
      ∀ r, deficit (g r) ≤ deficit (f r) := by
  classical
  let H (v : V) : T → V := fun r => g r v
  let S := univ.image H
  let q : V → ↥S := fun v => ⟨H v,mem_image_of_mem _ (mem_univ v)⟩
  have hq : Function.Surjective q := by
    rintro ⟨p,hp⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    exact ⟨v,rfl⟩
  letI : Nonempty ↥S := Nonempty.map q (inferInstance : Nonempty V)
  let read (r : T) (a : ↥S) := a.val r
  let f (r : T) (a : ↥S) := Function.invFun (read r) (read r a)
  refine ⟨↥S,inferInstance,inferInstance,q,f,hq,
    fun a b h => Subtype.ext (funext h),fun r a b h => congrArg (Function.invFun (read r)) h,?_⟩
  intro r
  have hs : univ.image (g r) ⊆ (univ.image (f r)).image (read r) := by
    intro a ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨f r (q v),mem_image_of_mem _ (mem_univ _),?_⟩
    exact Function.invFun_eq (f := read r) ⟨q v,rfl⟩
  exact Nat.sub_le_sub_right ((card_le_card hs).trans card_image_le) _

theorem paid_deficit [Nonempty V] [Nonempty I] [Nonempty J]
    (hc : Cuts U W) (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (h : Rates U X) (h' : Rates W Y)
    (hb : ∀ r p, boundary U (X r) p = boundary W (Y r) p)
    (P : Finset (I ⊕ J)) (g : L × Bool × Bool → V → V)
    (hg : ∀ r, Respects U W (X r) (Y r) (fun b c => g (r,b,c)))
    (hf : ∀ e ∉ P, ∀ r, g r (ends U W e).1 = g r (ends U W e).2) :
    3 * (∑ r, deficit (g r)) ≤ P.card * Fintype.card L := by
  obtain ⟨A,hA,dA,q,f,hq,hq',hfg,hdf⟩ := refine_labels g
  have hp : 3 * (∑ r, deficit (g r)) ≤ 3 * (∑ r, deficit (f r)) :=
    Nat.mul_le_mul_left 3 (sum_le_sum fun r _ => hdf r)
  refine hp.trans ?_
  cases subsingleton_or_nontrivial A with
  | inl ha =>
    have hz (r) : deficit (f r) = 0 :=
      Nat.sub_eq_zero_of_le ((card_le_univ _).trans (Fintype.card_le_one_iff_subsingleton.mpr ha))
    simp [hz]
  | inr ha =>
    have he := hc.fold hq
    have hh : 2 * Fintype.card A ≤ P.card := by
      refine he.count.trans ?_
      rw [← card_filter]
      apply card_le_card
      intro e hm
      by_contra hn
      have heq := hq' _ _ (hf e hn)
      cases e <;> exact (mem_filter.mp hm).2 heq
    have hg' (r) : Respects (fold U q) (fold W q) (X r) (Y r)
        (fun b c => f (r,b,c)) := fun b c =>
      ⟨fun i hi => hfg _ _ _ ((hg r b c).1 i hi),fun j hj => hfg _ _ _ ((hg r b c).2 j hj)⟩
    simp_rw [Fintype.sum_prod_type]
    exact (two_word_deficit he hs ht h h' (fun r p => hb r (p ∘ q)) hg').trans
      (Nat.mul_le_mul_right _ hh)

end
end RailBridge.CapWord
