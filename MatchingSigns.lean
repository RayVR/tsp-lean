import PairPermutation

/-!
# The product of the six permutation signs

Give each side of a cubic bipartite multigraph the same index type U.
A permutation B matches the three edge positions at each left vertex
to the three positions at each right vertex. The two ends of an edge
list its two matching indices in increasing order.
-/

namespace RailBridge.CycleClasses

open Finset Equiv Binary Paired

local notation "𝔽" => ZMod 2
variable {U : Type} [Fintype U] [DecidableEq U]

/-- The matching index moves to the other end of its edge, at the same position within the pair. -/
def respectsPairs (B : Perm (U × Fin 3)) (p : U ⊕ U → Perm (Fin 6))
    (σ : Fin 6 → Perm U) : Prop :=
  ∀ u m, let x := position (p (.inl u) m)
         let y := position (p (.inr (σ m u)) m)
         B (u,x.1) = (σ m u,y.1) ∧ x.2 = y.2

variable {B : Perm (U × Fin 3)} {p : U ⊕ U → Perm (Fin 6)} {σ : Fin 6 → Perm U}

private theorem sign_blocks (hb : respectsPairs B p σ) :
    (∏ m, Perm.sign (σ m)) = ∏ v, Perm.sign (p v) := by
  let L : Perm (U × Fin 6) := prodCongrRight fun u => p (.inl u)
  let R : Perm (U × Fin 6) := prodCongrRight fun u => p (.inr u)
  let P : Perm (U × Fin 6) := prodCongrLeft σ
  let D : Perm ((U × Fin 3) × Fin 2) := prodCongrLeft fun _ => B
  let H : U × Fin 6 ≃ (U × Fin 3) × Fin 2 :=
    (prodCongr (Equiv.refl _) position).trans (prodAssoc U _ _).symm
  have he : Perm.sign (R * P * L⁻¹) = Perm.sign D := by
    apply Perm.sign_eq_sign_of_equiv _ _ H
    intro x
    obtain ⟨⟨u,m⟩,rfl⟩ := L.surjective x
    rw [Perm.mul_apply,Perm.inv_apply_self,Perm.mul_apply]
    exact Prod.ext (hb u m).1.symm (hb u m).2.symm
  have hd : Perm.sign D = 1 := by
    rw [show D = prodCongrLeft (fun _ : Fin 2 => B) by rfl,Perm.sign_prodCongrLeft]
    simp [Fin.prod_univ_two,Int.units_mul_self]
  rw [hd,Perm.sign_mul,Perm.sign_mul,Perm.sign_inv] at he
  rw [Fintype.prod_sum_type,← Perm.sign_prodCongrLeft σ,
    ← Perm.sign_prodCongrRight,← Perm.sign_prodCongrRight]
  change Perm.sign P = Perm.sign L * Perm.sign R
  calc
    _ = (Perm.sign R * Perm.sign P * Perm.sign L) * (Perm.sign L * Perm.sign R) := by
      rw [← mul_assoc,mul_assoc (Perm.sign R * Perm.sign P),
        Int.units_mul_self,mul_one,mul_comm (Perm.sign R),mul_assoc,Int.units_mul_self,mul_one]
    _ = _ := by rw [he,one_mul]

/-- Edge endpoints in the two copies of U. -/
def ends (B : Perm (U × Fin 3)) (e : U × Fin 3) : (U ⊕ U) × (U ⊕ U) :=
  (.inl e.1,.inr (B e).1)

private def edgeAt (B : Perm (U × Fin 3)) (i : Fin 3) : U ⊕ U → U × Fin 3
  | .inl u => (u,i)
  | .inr u => B.symm (u,i)

omit [Fintype U] [DecidableEq U] in
private theorem edgeAt_ne (B : Perm (U × Fin 3)) (i j : Fin 3) (h : i ≠ j) (v : U ⊕ U) :
    edgeAt B i v ≠ edgeAt B j v := by
  cases v <;> simp [edgeAt,h]

private theorem edgeAt_star (B : Perm (U × Fin 3)) (v : U ⊕ U) :
    star (ends B) v = {edgeAt B 0 v,edgeAt B 2 v,edgeAt B 1 v} := by
  have hu (x : U × Fin 3) (u) : x.1 = u ↔ x = (u,0) ∨ x = (u,2) ∨ x = (u,1) := by
    obtain ⟨a,b⟩ := x
    have hh : b = 0 ∨ b = 2 ∨ b = 1 := by omega
    rcases hh with rfl|rfl|rfl <;> simp
  ext e
  cases v with
  | inl u => simpa [Paired.star,ends,edgeAt] using hu e u
  | inr u => simpa [Paired.star,ends,edgeAt,eq_symm_apply] using hu (B e) u

/-- A balanced list of six perfect matchings has positive sign if one double cover
generates its six complements. The ordering of the two sides is arbitrary. -/
theorem matching_signs {A : Type} {a b : U × Fin 3 → A}
    (hb : respectsPairs B p σ)
    (ho : ∀ v m n, m < n → (position (p v m)).1 = (position (p v n)).1 → p v m < p v n)
    (hd : ∀ e, a e ≠ b e)
    (h : ∀ t : A → 𝔽, Flow (ends B) (fun e => t (a e) + t (b e)))
    (t : A → Fin 6 → 𝔽)
    (ht : ∀ e, t (a e) + t (b e) = 1 + inPair (p (.inl e.1)) e.2) :
    ∏ m, Perm.sign (σ m) = 1 := by
  let x (e : U × Fin 3) := inPair (p (.inl e.1)) e.2
  have hx (i v) : x (edgeAt B i v) = inPair (p v) i := by
    cases v with
    | inl => rfl
    | inr u =>
      funext m
      obtain ⟨w,rfl⟩ := (σ m).surjective u
      have he := (hb w m).1
      let e := B.symm (σ m w,i)
      have hh : (position (p (.inl e.1) m)).1 = e.2 ↔
          (position (p (.inr (σ m w)) m)).1 = i := by
        constructor
        · intro hi
          have heq : (σ m e.1,(position (p (.inr (σ m e.1)) m)).1) = (σ m w,i) := by
            rw [← (hb e.1 m).1,hi,Prod.mk.eta]
            exact B.apply_symm_apply _
          rw [← (σ m).injective (congrArg Prod.fst heq)]
          exact congrArg Prod.snd heq
        · intro hi
          rw [hi] at he
          have heq : e = (w,(position (p (.inl w) m)).1) := (B.symm_apply_eq.mpr he.symm)
          rw [heq]
      change (if (position (p (.inl e.1) m)).1 = e.2 then (1 : 𝔽) else 0) = _
      rw [if_congr hh rfl rfl]
      rfl
  have he := six_sign hd h (edgeAt B 0) (edgeAt B 2) (edgeAt B 1)
    (edgeAt_ne _ _ _ (by decide)) (edgeAt_ne _ _ _ (by decide)) (edgeAt_ne _ _ _ (by decide))
    (edgeAt_star B) x (fun e => inPair_card _ _) (fun v => by rw [hx,hx,hx,inPair_sum]) t ht
  simp only [hx] at he
  rw [sign_blocks hb]
  apply Additive.ofMul.injective
  rw [ofMul_prod]
  simp_rw [fun v => sign_of_pairs (p v) (ho v)]
  rw [← sum_smul,he,zero_smul]
  rfl

#print axioms matching_signs

end RailBridge.CycleClasses
