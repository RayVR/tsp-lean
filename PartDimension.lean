import PartOrthogonal

/-!
# The dimension of the sum of three label spaces

If only constants give relations, two values specify each relation.
The dimension bound then limits the total number of labels.
-/

namespace RailBridge.PairRank
open Module Finset
noncomputable section

variable {I A B C : Type}

private def labels (a : I → A) (b : I → B) (c : I → C) :
    ((A → ZMod 2) × (B → ZMod 2) × (C → ZMod 2)) →ₗ[ZMod 2] (I → ZMod 2) where
  toFun p i := p.1 (a i) + p.2.1 (b i) + p.2.2 (c i)
  map_add' := by
    intro x y
    funext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    abel
  map_smul' := by
    intro t x
    funext i
    simp [mul_add]

private theorem kernel (r : I) (a : I → A) (b : I → B) (c : I → C)
    (ha : Function.Surjective a) (hb : Function.Surjective b) (hc : Function.Surjective c)
    (hrel : ∀ (f : A → ZMod 2) (g : B → ZMod 2) (h : C → ZMod 2),
      (∀ i, f (a i) + g (b i) + h (c i) = 0) →
      (∀ i j, f (a i) = f (a j)) ∧ (∀ i j, g (b i) = g (b j))) :
    finrank (ZMod 2) (LinearMap.ker (labels a b c)) ≤ 2 := by
  let K := LinearMap.ker (labels a b c)
  let L : K →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun x => (x.val.1 (a r), x.val.2.1 (b r))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hz (x : K) (i : I) :
      x.val.1 (a i) + x.val.2.1 (b i) + x.val.2.2 (c i) = 0 :=
    congrFun (LinearMap.mem_ker.mp x.property) i
  have hinj : Function.Injective L := by
    intro x y hxy
    obtain ⟨xf,xg⟩ := hrel _ _ _ (hz x)
    obtain ⟨yf,yg⟩ := hrel _ _ _ (hz y)
    have hf (i : I) : x.val.1 (a i) = y.val.1 (a i) :=
      (xf i r).trans ((congrArg Prod.fst hxy).trans (yf r i))
    have hg (i : I) : x.val.2.1 (b i) = y.val.2.1 (b i) :=
      (xg i r).trans ((congrArg Prod.snd hxy).trans (yg r i))
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext u
      obtain ⟨i,rfl⟩ := ha u
      exact hf i
    · funext u
      obtain ⟨i,rfl⟩ := hb u
      exact hg i
    · funext u
      obtain ⟨i,rfl⟩ := hc u
      have e := (hz x i).trans (hz y i).symm
      rw [hf i,hg i] at e
      exact add_left_cancel e
  simpa [finrank_prod,K] using LinearMap.finrank_le_finrank_of_injective hinj

variable [Fintype I] [Fintype A] [Fintype B] [Fintype C]

theorem label_bound (r : I) (z : I → ZMod 2) (a : I → A) (b : I → B) (c : I → C)
    (ha : Function.Surjective a) (hb : Function.Surjective b) (hc : Function.Surjective c)
    (hrel : ∀ (f : A → ZMod 2) (g : B → ZMod 2) (h : C → ZMod 2),
      (∀ i, f (a i) + g (b i) + h (c i) = 0) →
      (∀ i j, f (a i) = f (a j)) ∧ (∀ i j, g (b i) = g (b j)))
    (hdot : ∀ (f f' : A → ZMod 2) (g g' : B → ZMod 2) (h h' : C → ZMod 2),
      ∑ i, z i * ((f (a i) + g (b i) + h (c i)) *
        (f' (a i) + g' (b i) + h' (c i))) = 0) :
    2 * (Fintype.card A + Fintype.card B + Fintype.card C) ≤
      Fintype.card I + (univ.filter fun i => z i = 0).card + 4 := by
  have hk := kernel r a b c ha hb hc hrel
  have hr := isotropic_bound z (LinearMap.range (labels a b c)) (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact hdot x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2)
  have he := LinearMap.finrank_range_add_finrank_ker (labels a b c)
  simp only [finrank_prod,finrank_pi] at he
  omega

#print axioms label_bound
end
end RailBridge.PairRank
