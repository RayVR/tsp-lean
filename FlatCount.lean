import LabelRank
import Mathlib.FieldTheory.Finite.Basic

/-!
# Count flat binary labels

The constraint values give each normalized binary label function. A
dimension comparison gives the required count.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {I V J : Type} [Fintype I] [Fintype V] [DecidableEq V]
    [DecidableEq J] {l : V → J} {f : I → V → V}
    {O : Finset J} {D : Finset (I × V × V)}

theorem flat_count (hl : Function.Surjective l) (ho : O.Nonempty)
    (hf : ∀ i u v, l u = l v → f i u = f i v)
    (hd : ∀ F : I → V → ZMod 2,
      (∀ i u v, f i u = f i v → F i u = F i v) →
      (∀ d ∈ D, F d.1 d.2.1 = F d.1 d.2.2) →
      (∀ u v, l u ∈ O → l v ∈ O → ∑ i, F i u = ∑ i, F i v) →
      ∀ i u v, F i u = F i v) :
    (∑ i, ((univ.image (f i)).card - 1)) ≤ O.card - 1 + D.card := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨o,ho⟩ := ho
  obtain ⟨v₀,hv₀⟩ := hl o
  let Q : I → Finset V := fun i => (univ.image (f i)).erase (f i v₀)
  let R : Finset J := O.erase o
  let val (x : ∀ i, ↥(Q i) → ZMod 2) (i : I) (w : V) : ZMod 2 :=
    if hw : w ∈ Q i then x i ⟨w,hw⟩ else 0
  let ext (x : ∀ i, ↥(Q i) → ZMod 2) (i : I) (v : V) : ZMod 2 :=
    val x i (f i v)
  have hval_add (x y : ∀ i, ↥(Q i) → ZMod 2) (i : I) (w : V) :
      val (x + y) i w = val x i w + val y i w := by
    by_cases hw : w ∈ Q i <;> simp [val,hw]
  have hval_smul (c : ZMod 2) (x : ∀ i, ↥(Q i) → ZMod 2) (i : I) (w : V) :
      val (c • x) i w = c * val x i w := by
    by_cases hw : w ∈ Q i <;> simp [val,hw]
  have hext_base (x : ∀ i, ↥(Q i) → ZMod 2) (i : I) : ext x i v₀ = 0 := by
    simp [ext,val,Q]
  have hrep_ex (r : ↥R) : ∃ v, l v = r.1 := hl r.1
  let rep (r : ↥R) : V := Classical.choose (hrep_ex r)
  have hrep (r : ↥R) : l (rep r) = r.1 := Classical.choose_spec (hrep_ex r)
  let T : (∀ i, ↥(Q i) → ZMod 2) →ₗ[ZMod 2]
      ((↥R → ZMod 2) × (↥D → ZMod 2)) :=
    { toFun := fun x =>
        (fun r => ∑ i, ext x i (rep r),
          fun d => ext x d.1.1 d.1.2.1 - ext x d.1.1 d.1.2.2)
      map_add' := fun x y => by
        ext r
        · simp [ext,hval_add,sum_add_distrib]
        · simp [ext,hval_add,add_sub_add_comm]
      map_smul' := fun c x => by
        ext r
        · simp [ext,hval_smul,mul_sum]
        · simp [ext,hval_smul,mul_sub] }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum_zero (v : V) (hv : l v ∈ O) : ∑ i, ext x i v = 0 := by
      by_cases heq : l v = o
      · have hext : ∀ i, ext x i v = 0 := fun i => by
          have hfi : f i v = f i v₀ := hf i v v₀ (heq.trans hv₀.symm)
          simpa only [ext,hfi] using hext_base x i
        simp [hext]
      · have hr : l v ∈ R := mem_erase.mpr ⟨heq,hv⟩
        let r : ↥R := ⟨l v,hr⟩
        have hext : ∀ i, ext x i v = ext x i (rep r) := fun i => by
          simp only [ext,hf i v (rep r) (hrep r).symm]
        rw [show (∑ i, ext x i v) = ∑ i, ext x i (rep r) by simp only [hext]]
        exact congrFun (congrArg Prod.fst hx) r
    have hD : ∀ d ∈ D, ext x d.1 d.2.1 = ext x d.1 d.2.2 := by
      intro d hd'
      let q : ↥D := ⟨d,hd'⟩
      have hq := congrFun (congrArg Prod.snd hx) q
      change ext x d.1 d.2.1 - ext x d.1 d.2.2 = 0 at hq
      exact sub_eq_zero.mp hq
    have hconst : ∀ i u v, ext x i u = ext x i v :=
      hd (ext x) (fun i u v huv => by simp only [ext,huv]) hD
        (fun u v hu hv => by rw [hsum_zero u hu,hsum_zero v hv])
    funext i q
    rcases mem_image.mp (mem_of_mem_erase q.2) with ⟨v,_,hv⟩
    have hxq : ext x i v = x i q := by simp [ext,val,hv,q.2]
    rw [← hxq,hconst i v v₀,hext_base]
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hdom : Module.finrank (ZMod 2) (∀ i, ↥(Q i) → ZMod 2) =
      ∑ i, ((univ.image (f i)).card - 1) := by
    rw [Module.finrank_pi_fintype]
    refine sum_congr rfl fun i _ => ?_
    rw [Module.finrank_pi,Fintype.card_coe]
    exact card_erase_of_mem (mem_image_of_mem (f i) (mem_univ v₀))
  have hcod : Module.finrank (ZMod 2) ((↥R → ZMod 2) × (↥D → ZMod 2)) =
      O.card - 1 + D.card := by
    rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi]
    simp only [Fintype.card_coe]
    rw [show R.card = O.card - 1 from card_erase_of_mem ho]
  rw [hdom,hcod] at hle
  exact hle

end
end RailBridge.Paired
