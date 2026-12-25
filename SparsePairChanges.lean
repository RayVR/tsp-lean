import LocalCircuits

/-!
# Changes in at most two groups span all changes

Keep equal bits on each pair. First correct one pair at a time.
The remainder uses only internal edges and splits by group.
-/

namespace RailBridge.Pairs

open Finset Module
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2
variable {I J B : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {R : Equiv.Perm (I × Bool)} {u v : J → I × Bool} {site : I → B}
variable [DecidableEq B]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq B] in
theorem equal_at (x : ↥(stable R u v)) (j) : x.val (u j) = x.val (v j) :=
  (mem_stable.mp x.property).1 j

omit [Fintype I] [DecidableEq I] [Fintype J] in
private theorem restrict_groups (h : Doubled R u v site) (x : ↥(stable R u v))
    (A : Finset B)
    (ha : ∀ p, site p.1 ≠ site (R p).1 → x.val p ≠ 0 →
      site p.1 ∈ A ∧ site (R p).1 ∈ A) :
    ∃ y : ↥(stable R u v), (∀ p, y.val p = if site p.1 ∈ A then x.val p else 0) ∧
        (∀ j, y.val (u j) = x.val (u j)) ∧
        ∀ i, change R y.val (i,false) ≠ 0 → site i ∈ A := by
  let z (p : I × Bool) := if site p.1 ∈ A then x.val p else 0
  have kept (p) (hp : site p.1 ≠ site (R p).1) : z p = x.val p := by
    by_cases hx : x.val p = 0
    · simp [z,hx]
    exact if_pos (ha p hp hx).1
  have step (p) : change R z p = if site p.1 ∈ A then change R x.val p else 0 := by
    have ho : z (R.symm p) = if site p.1 ∈ A then x.val (R.symm p) else 0 := by
      by_cases he : site (R.symm p).1 = site p.1
      · simp [z,he]
      by_cases hx : x.val (R.symm p) = 0
      · simp [z,hx]
      have hq := ha (R.symm p) (by simpa using he) hx
      rw [Equiv.apply_symm_apply] at hq
      simp [z,hq.1,hq.2]
    unfold change
    rw [ho]
    simp only [z]
    split_ifs <;> simp
  have hz : z ∈ stable R u v := by
    apply mem_stable.mpr
    constructor
    · intro j
      rw [kept _ (h.paid j).1,kept _ (h.paid j).2,equal_at x j]
    intro i
    rw [step,step,(mem_stable.mp x.property).2 i]
  refine ⟨⟨z,hz⟩,fun _ => rfl,fun j => kept _ (h.paid j).1,fun i hi => ?_⟩
  by_contra hn
  exact hi ((step _).trans (if_neg hn))

private theorem single_pair (h : Doubled R u v site) (k : J) :
    ∃ y : ↥(stable R u v), (∀ j, y.val (u j) = if j = k then 1 else 0) ∧
      ∃ A : Finset B, A.card ≤ 2 ∧ ∀ i, change R y.val (i,false) ≠ 0 → site i ∈ A := by
  let a (p : I × Bool) : 𝔽 := if p = u k ∨ p = v k then 1 else 0
  have hu (j) : a (u j) = if j = k then 1 else 0 := by simp [a,h.apart,h.first.eq_iff]
  have hv (j) : a (v j) = if j = k then 1 else 0 := by
    simp [a,fun i l => (h.apart i l).symm,h.second.eq_iff]
  have h0 : Sums u v a 0 := by intro j; rw [hu,hv,bit_cancel]; rfl
  obtain ⟨x,hx,hp⟩ := h.extend a h0 (by intro g; simp)
  have he (j) : x (u j) = if j = k then 1 else 0 := (hp j).1.trans (hu j)
  have he' (j) : x (v j) = if j = k then 1 else 0 := (hp j).2.trans (hv j)
  let A : Finset B := {site (u k).1,site (R (u k)).1}
  have ha (p) (hm : site p.1 ≠ site (R p).1) (hn : x p ≠ 0) :
      site p.1 ∈ A ∧ site (R p).1 ∈ A := by
    rcases (h.outside p).mp hm with ⟨j,rfl⟩|⟨j,rfl⟩
    · have hj : j = k := by by_contra ht; exact hn ((he j).trans (if_neg ht))
      simp [hj,A]
    have hj : j = k := by by_contra ht; exact hn ((he' j).trans (if_neg ht))
    subst j
    rcases h.parallel k with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [A,h₁,h₂]
  have hx' : x ∈ stable R u v :=
    mem_stable.mpr ⟨fun j => (he j).trans (he' j).symm,hx⟩
  obtain ⟨y,_,hy,hd⟩ := restrict_groups h ⟨x,hx'⟩ A ha
  exact ⟨y,fun j => (hy j).trans (he j),A,card_le_two,hd⟩

variable [Fintype B]

omit [Fintype I] [Fintype J] [DecidableEq I] in
private theorem internal_sum (h : Doubled R u v site) (x : ↥(stable R u v))
    (hx : ∀ j, x.val (u j) = 0) :
    ∃ z : B → ↥(stable R u v), x = ∑ b, z b ∧
      ∀ b i, change R (z b).val (i,false) ≠ 0 → site i ∈ ({b} : Finset B) := by
  have ha (b : B) (p) (hp : site p.1 ≠ site (R p).1) (hne : x.val p ≠ 0) :
      site p.1 ∈ ({b} : Finset B) ∧ site (R p).1 ∈ ({b} : Finset B) := by
    rcases (h.outside p).mp hp with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact (hne (hx j)).elim
    exact (hne ((equal_at x j).symm.trans (hx j))).elim
  choose z hz _ he using fun b => restrict_groups h x {b} (ha b)
  refine ⟨z,Subtype.ext (funext fun p => ?_),he⟩
  simp [Submodule.coe_sum,Finset.sum_apply,hz]

/-- Each nonzero functional detects a change that affects at most two groups. -/
theorem Doubled.sparse (h : Doubled R u v site) (f : Dual 𝔽 ↥(stable R u v)) (hf : f ≠ 0) :
    ∃ x : ↥(stable R u v), f x ≠ 0 ∧ ∃ A : Finset B, A.card ≤ 2 ∧
      ∀ i, change R x.val (i,false) ≠ 0 → site i ∈ A := by
  by_contra hn
  have vanish (x : ↥(stable R u v)) (A : Finset B) (ha : A.card ≤ 2)
      (hs : ∀ i, change R x.val (i,false) ≠ 0 → site i ∈ A) : f x = 0 := by
    by_contra hx
    exact hn ⟨x,hx,A,ha,hs⟩
  choose y hy hA using single_pair h
  have hfy (j) : f (y j) = 0 := by
    obtain ⟨A,ha,hs⟩ := hA j
    exact vanish _ _ ha hs
  apply hf
  refine LinearMap.ext fun x => ?_
  let w := ∑ j, x.val (u j) • y j
  have hx (k) : (x+w).val (u k) = 0 := by
    simp only [w,Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      Pi.add_apply,Finset.sum_apply,Pi.smul_apply,hy,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp [bit_cancel]
  obtain ⟨z,hz,hs⟩ := internal_sum h (x+w) hx
  have he : f (x+w) = 0 := by
    rw [hz,map_sum]
    exact sum_eq_zero fun b _ => vanish _ {b} (by simp) (hs b)
  simpa [w,hfy] using he

#print axioms Doubled.sparse

end
end RailBridge.Pairs
