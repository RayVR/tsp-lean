import PairedFlow

/-!
# Independent changes inside a group of visits

Identify the two ends of each pair within each group.
The local circuit condition permits arbitrary changes in one group
while the two edges of each exterior pair keep equal values.
-/

namespace RailBridge.Pairs

open Finset Module
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2
variable {I J B : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {R : Equiv.Perm (I × Bool)} {u v : J → I × Bool} {site : I → B}

/-- Test one group at a time. Give each visit a bit.
Require equality on the two visits to each vertex outside the group and along
internal edges. Require equal endpoint sums on each pair. The two visits to
each vertex in the group must then agree. -/
def LocalCircuit (R : Equiv.Perm (I × Bool)) (u v : J → I × Bool) (site : I → B) : Prop :=
  ∀ b (q : I × Bool → 𝔽), (∀ i, site i ≠ b → q (i,false) = q (i,true)) →
    (∀ p, site p.1 = site (R p).1 → q p = q (R p)) →
    (∀ j, q (u j) + q (R (u j)) = q (v j) + q (R (v j))) →
    ∀ i, q (i,false) = q (i,true)

def equalPairs (u v : J → I × Bool) : Submodule 𝔽 (I × Bool → 𝔽) where
  carrier := {x | ∀ j, x (u j) = x (v j)}
  zero_mem' _ := rfl
  add_mem' := by
    intro x y hx hy j
    exact congrArg₂ (· + ·) (hx j) (hy j)
  smul_mem' := by
    intro c x hx j
    exact congrArg (c • ·) (hx j)

def stable (R : Equiv.Perm (I × Bool)) (u v : J → I × Bool) :
    Submodule 𝔽 (I × Bool → 𝔽) := equalPairs u v ⊓ LinearMap.ker (boundary R)

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem mem_stable {x : I × Bool → 𝔽} :
    x ∈ stable R u v ↔ (∀ j, x (u j) = x (v j)) ∧ balanced R x := by
  rw [balanced_iff]
  rfl

private def prescribeAt (R : Equiv.Perm (I × Bool)) (u v : J → I × Bool) (site : I → B)
    (b : B) : (↥(equalPairs u v) × (I → 𝔽)) →ₗ[𝔽] (I × Bool → 𝔽) where
  toFun t p := change R t.1.val p + if site p.1 = b then 0 else t.2 p.1
  map_add' := by
    intro x y
    funext p
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,change_add,Pi.add_apply]
    split_ifs
    · simp only [add_zero]
    exact add_add_add_comm _ _ _ _
  map_smul' := by
    intro c x
    funext p
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,change_smul,
      RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_add]
    split_ifs <;> simp only [mul_zero]

omit [Fintype I] in
private theorem at_one (R : Equiv.Perm (I × Bool)) (p : I × Bool) :
    change R (Pi.single p 1) = Pi.single p 1 + Pi.single (R p) 1 := by
  funext a
  simp [change,Pi.single_apply,Equiv.symm_apply_eq]

omit [Fintype I] [Fintype J] in
private theorem at_pair (h : Doubled R u v site) (j : J) :
    (Pi.single (u j) 1 + Pi.single (v j) 1 : I × Bool → 𝔽) ∈ equalPairs u v := by
  intro k
  simp [Pi.single_apply,h.apart,fun i l => (h.apart i l).symm,
    h.first.eq_iff,h.second.eq_iff]

omit [Fintype J] in
theorem Doubled.local_free (h : Doubled R u v site) (hl : LocalCircuit R u v site)
    (b : B) (z : I → 𝔽) :
    ∃ x : ↥(stable R u v), ∀ i, site i = b → change R x.val (i,false) = z i := by
  let L := prescribeAt R u v site b
  let d (p : I × Bool) := if site p.1 = b then z p.1 else 0
  suffices hd : d ∈ LinearMap.range L by
    obtain ⟨⟨x,y⟩,he⟩ := hd
    have eq (i : I) (t : Bool) : change R x.val (i,t) + (if site i = b then 0 else y i)
        = if site i = b then z i else 0 := congrFun he (i,t)
    have hx : x.val ∈ stable R u v :=
      mem_stable.mpr ⟨x.property,fun i => add_right_cancel ((eq i false).trans (eq i true).symm)⟩
    exact ⟨⟨_,hx⟩,fun i hi => by simpa only [hi,if_true,add_zero] using eq i false⟩
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let q (p : I × Bool) := φ (Pi.single p 1)
  have hz (x : ↥(equalPairs u v)) (y : I → 𝔽) : φ (L (x,y)) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hφ _ ⟨(x,y),rfl⟩
  have he (x : I × Bool → 𝔽) (hx : x ∈ equalPairs u v) : φ (change R x) = 0 := by
    have ht : L (⟨x,hx⟩,0) = change R x := by
      funext p
      simp [L,prescribeAt]
    rw [← ht]
    exact hz _ _
  have ho (i) (hi : site i ≠ b) : q (i,false) = q (i,true) := by
    have ht : L (0,Pi.single i 1) = Pi.single (i,false) 1 + Pi.single (i,true) 1 := by
      funext p
      rcases p with ⟨a,_|_⟩ <;> by_cases ha : a = i <;>
        simp [L,prescribeAt,change,Pi.single_apply,ha,hi]
    have hh := hz 0 (Pi.single i 1)
    rw [ht,map_add] at hh
    exact (bit_eq _ _).mp hh
  have hi (p) (hp : site p.1 = site (R p).1) : q p = q (R p) := by
    have ht : (Pi.single p 1 : I × Bool → 𝔽) ∈ equalPairs u v := by
      intro j
      have hu : u j ≠ p := fun ha => (h.paid j).1 (ha.symm ▸ hp)
      have hv : v j ≠ p := fun ha => (h.paid j).2 (ha.symm ▸ hp)
      simp [Pi.single_apply,hu,hv]
    have hh := he _ ht
    rw [at_one,map_add] at hh
    exact (bit_eq _ _).mp hh
  have hp (j) : q (u j) + q (R (u j)) = q (v j) + q (R (v j)) := by
    have ht := he _ (at_pair h j)
    have ha (x y : I × Bool → 𝔽) : change R (x+y) = change R x + change R y :=
      funext (change_add _ _)
    rw [ha,at_one,at_one,map_add,map_add,map_add] at ht
    exact (bit_eq _ _).mp ht
  have hall := hl b q ho hi hp
  rw [read_dual,Fintype.sum_prod_type]
  refine sum_eq_zero fun i _ => ?_
  rw [Fintype.sum_bool]
  change d (i,true) * q (i,true) + d (i,false) * q (i,false) = 0
  rw [hall]
  exact bit_cancel _

#print axioms Doubled.local_free

end
end RailBridge.Pairs
