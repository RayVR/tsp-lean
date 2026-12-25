import PairedEdges

/-!
# Extension of a flow from pairs of edges

The two edges of a pair can have prescribed bits if their sums give a flow.
Internal edges correct the degree parities within each group.
-/

namespace RailBridge.Pairs

open Finset Module
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2
variable {I J B : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {R : Equiv.Perm (I × Bool)} {u v : J → I × Bool} {site : I → B}

omit [Fintype I] [DecidableEq I] [Fintype J] in
private theorem pair_inj (h : Doubled R u v site) :
    Function.Injective (fun j : J × Bool => if j.2 then u j.1 else v j.1) := by
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ hij <;> simp only [Bool.false_eq_true,if_false,if_true] at hij
  · rw [h.second hij]
  · exact (h.apart j i hij.symm).elim
  · exact (h.apart i j hij).elim
  rw [h.first hij]

omit [DecidableEq I] in
theorem Doubled.sum_pairs (h : Doubled R u v site) {M : Type} [AddCommMonoid M]
    (f : I × Bool → M) (hz : ∀ p, site p.1 = site (R p).1 → f p = 0) :
    ∑ p, f p = ∑ j, (f (u j) + f (v j)) := by
  let e (j : J × Bool) := if j.2 then u j.1 else v j.1
  have ho (p) (hp : p ∉ Set.range e) : f p = 0 := by
    apply hz
    by_contra hn
    rcases (h.outside p).mp hn with ⟨j,hj⟩|⟨j,hj⟩
    · exact hp ⟨(j,true),hj⟩
    exact hp ⟨(j,false),hj⟩
  have he := Fintype.sum_of_injective e (pair_inj h) (fun j => f (e j)) f ho (fun _ => rfl)
  rw [← he,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,e,if_true,Bool.false_eq_true,if_false]

omit [DecidableEq I] in
private theorem site_sum (h : Doubled R u v site) {x : I × Bool → 𝔽} {s : J → 𝔽}
    (hx : Sums u v x s) (f : B → 𝔽) :
    ∑ i, boundary R x i * f (site i) =
    ∑ j, s j * (f (site (u j).1) + f (site (R (u j)).1)) := by
  rw [boundary_eval R x (fun i => f (site i)),h.sum_pairs]
  · refine sum_congr rfl fun j _ => ?_
    rw [← hx j,add_mul,h.same j f]
  intro p hp
  simp only [hp,bit_cancel,mul_zero]

omit [DecidableEq I] in
theorem Doubled.descend (h : Doubled R u v site) {x : I × Bool → 𝔽} {s : J → 𝔽}
    (he : balanced R x) (hx : Sums u v x s) : Conserved R u site s := by
  intro f
  rw [← site_sum h hx f,balanced_iff.mp he]
  simp

omit [Fintype I] [DecidableEq I] in
def internal (R : Equiv.Perm (I × Bool)) (site : I → B) :
    Submodule 𝔽 (I × Bool → 𝔽) where
  carrier := {x | ∀ p, site p.1 ≠ site (R p).1 → x p = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro x y hx hy p hp
    simp only [Pi.add_apply,hx p hp,hy p hp,add_zero]
  smul_mem' := by
    intro c x hx p hp
    simp only [Pi.smul_apply,hx p hp,smul_zero]

theorem read_dual {A : Type} [Fintype A] [DecidableEq A]
    (t : Dual 𝔽 (A → 𝔽)) (z : A → 𝔽) :
    t z = ∑ i, z i * t (Pi.single i 1) := by
  conv => lhs; rw [← univ_sum_single z,map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : (Pi.single i (z i) : A → 𝔽) = z i • (Pi.single i 1 : A → 𝔽) := by
    funext j
    simp [Pi.single_apply,mul_ite]
  rw [hi,map_smul]
  rfl

/-- Correct parities within the groups. The exterior values stay fixed. -/
private theorem correct_inside (hi : ∀ f : I → 𝔽, (∀ p, site p.1 = site (R p).1 → f p.1 = f (R p).1) →
      ∃ g : B → 𝔽, ∀ i, f i = g (site i))
    (x : I × Bool → 𝔽) (hx : ∀ g : B → 𝔽, ∑ i, boundary R x i * g (site i) = 0) :
    ∃ y : I × Bool → 𝔽, balanced R y ∧ ∀ p, site p.1 ≠ site (R p).1 → y p = x p := by
  suffices hmem : boundary R x ∈ (internal R site).map (boundary R) by
    obtain ⟨z,hz,he⟩ := hmem
    have h0 : ∀ p, site p.1 ≠ site (R p).1 → z p = 0 := hz
    refine ⟨x+z,balanced_iff.mpr ?_,fun p hp => ?_⟩
    · rw [map_add,he]
      funext i
      exact bit_cancel _
    · rw [Pi.add_apply,h0 p hp,add_zero]
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let f (i : I) := φ (Pi.single i 1)
  have hi' (p) (hp : site p.1 = site (R p).1) : f p.1 = f (R p).1 := by
    have hz : (Pi.single p 1 : I × Bool → 𝔽) ∈ internal R site := by
      intro q hq
      have he : q ≠ p := fun eq => hq (eq.symm ▸ hp)
      simp [Pi.single_apply,he]
    have h0 := (Submodule.mem_dualAnnihilator _).mp hφ _ ⟨_,hz,rfl⟩
    rw [boundary_one,map_add] at h0
    exact (bit_eq _ _).mp h0
  obtain ⟨g,hg⟩ := hi f hi'
  rw [read_dual]
  change (∑ i, boundary R x i * f i) = 0
  simp_rw [hg]
  exact hx g

/-- Keep each prescribed exterior bit when all exterior edges occur in pairs. -/
theorem Doubled.extend (h : Doubled R u v site) (x : I × Bool → 𝔽)
    {s : J → 𝔽} (hx : Sums u v x s) (hs : Conserved R u site s) :
    ∃ y : I × Bool → 𝔽, balanced R y ∧ ∀ j, y (u j) = x (u j) ∧ y (v j) = x (v j) := by
  obtain ⟨y,hy,he⟩ := correct_inside h.inside x fun g => (site_sum h hx g).trans (hs g)
  exact ⟨y,hy,fun j => ⟨he _ (h.paid j).1,he _ (h.paid j).2⟩⟩

/-- Set all unused exterior bits to zero. Only the first edges need to be distinct. -/
theorem partial_lift (hi : ∀ f : I → 𝔽, (∀ p, site p.1 = site (R p).1 → f p.1 = f (R p).1) →
      ∃ g : B → 𝔽, ∀ i, f i = g (site i))
    (hu : Function.Injective u) (ha : ∀ j k, u j ≠ v k)
    (hp : ∀ j, site (u j).1 ≠ site (R (u j)).1 ∧ site (v j).1 ≠ site (R (v j)).1)
    {s : J → 𝔽} (hs : Conserved R u site s) :
    ∃ x : I × Bool → 𝔽, balanced R x ∧ Sums u v x s := by
  let x := Function.extend u s (fun _ => 0)
  have he (j) : x (u j) = s j := hu.extend_apply _ _ _
  have hz (p) (hn : p ∉ Set.range u) : x p = 0 := by
    simp [x,Function.extend,show ¬ ∃ i, u i = p from hn]
  have hx (g : B → 𝔽) : ∑ i, boundary R x i * g (site i) = 0 := by
    rw [boundary_eval R x (fun i => g (site i)),← hs g]
    exact (Fintype.sum_of_injective u hu _ _
      (fun p hn => by rw [hz p hn,zero_mul]) (fun j => by rw [he])).symm
  obtain ⟨y,hy,hyx⟩ := correct_inside hi x hx
  refine ⟨y,hy,fun j => ?_⟩
  have hn : v j ∉ Set.range u := fun ⟨k,hk⟩ => ha k j hk
  rw [hyx _ (hp j).1,hyx _ (hp j).2,he,hz _ hn,add_zero]

theorem Doubled.lift (h : Doubled R u v site) {s : J → 𝔽} (hs : Conserved R u site s) :
    ∃ x : I × Bool → 𝔽, balanced R x ∧ Sums u v x s :=
  partial_lift h.inside h.first h.apart h.paid hs

#print axioms Doubled.descend
#print axioms Doubled.extend
#print axioms Doubled.lift

end
end RailBridge.Pairs
