import OpenShore

/-!
# Change of labels in a local rule

A change of the labels of the children or edges preserves the rule.
The order of the two ends of an edge is free.
-/
namespace CutParityLaw

open Finset

noncomputable section


variable {I B J D : Type} [Fintype I] [Fintype B] [Fintype J] [Fintype D]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    {v : Fin 4 → J × Fin 4} {d : D → (J × Fin 4) × (J × Fin 4)}

theorem HasRule.transfer {k : Fin 3} (hc : HasRule u e k) (η : I ≃ J) (β : B ≃ D)
    (hv : ∀ j, v j = (η (u j).1,(u j).2))
    (hd : ∀ b, let l := (η (e b).1.1,(e b).1.2); let r := (η (e b).2.1,(e b).2.2)
      d (β b) = (l,r) ∨ d (β b) = (r,l)) : HasRule v d k := by
  obtain ⟨Ω,_,μ,r,t,m,h⟩ := hc
  refine ⟨Ω,_,μ,r,fun x j => t x (η.symm j),fun x s => m x (β.symm s),
    h.nonneg,h.root,fun j => h.outputs (η.symm j),?_,?_,fun s => h.bound (β.symm s)⟩
  · intro x f hf i j
    obtain ⟨p,rfl⟩ := η.surjective i
    obtain ⟨q,rfl⟩ := η.surjective j
    apply h.connected x (f ∘ η) _ p q
    intro b hb
    have h₁ := hf (β b) (by simpa using hb)
    rcases hd b with he|he <;> simp only [lower,he] at h₁
    · exact h₁
    · exact h₁.symm
  · intro x f
    let z (p : I × Fin 4) := f (η p.1,p.2)
    have hs : (∑ j, pins (t x (η.symm j)) (fun i => f (j,i))) =
        ∑ i, pins (t x i) (fun l => z (i,l)) := by
      rw [← Equiv.sum_comp η]
      simp [z]
    have he : crossing d (fun s => m x (β.symm s)) f = crossing e (m x) z := by
      unfold crossing
      rw [← Equiv.sum_comp β]
      apply sum_congr rfl
      intro b _
      rcases hd b with hb|hb
      · simp only [hb,z,Equiv.symm_apply_apply]
      · simp only [hb,z,Equiv.symm_apply_apply]
        by_cases ht : z (e b).1 = z (e b).2
        · simp [z] at ht; simp [ht]
        · have hr := Ne.symm ht
          simp [z] at ht hr
          simp [ht,hr]
    rw [hs,he,show f ∘ v = z ∘ u by funext j; simp [hv,z]]
    exact h.even x z

theorem Connector.transfer (hc : Connector u e) (η : I ≃ J) (β : B ≃ D)
    (hv : ∀ j, v j = (η (u j).1,(u j).2))
    (hd : ∀ b, let l := (η (e b).1.1,(e b).1.2); let r := (η (e b).2.1,(e b).2.2)
      d (β b) = (l,r) ∨ d (β b) = (r,l)) : Connector v d := by
  exact fun k => HasRule.transfer (hc k) η β hv hd

#print axioms HasRule.transfer
#print axioms Connector.transfer

end
end CutParityLaw
