import RootWiring
import ConnectorTransport

/-!
# Port permutations for an open graph of triangles

A bijection of all port incidences gives one port permutation at each child.
These permutations preserve the connector property.
-/

namespace CutParityLaw.Triangles

noncomputable section

/-- A bijective wiring with the same child graph has the connector property. -/
theorem transfer_ports {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq B]
    (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (u : Fin 4 → J × Fin 4) (e : B → (J × Fin 4) × (J × Fin 4))
    (hu : Function.Bijective (pinList u e))
    (η : Child r ≃ J) (β : Inner R r ≃ B) (σ : Equiv.Perm (Fin 4))
    (hv : ∀ j, (u (σ j)).1 = η (openPorts R r hR htri (fun _ => Equiv.refl (Fin 4)) j).1)
    (he : ∀ b,
      let l := η (lower (openWire R r (fun _ => Equiv.refl (Fin 4))) b).1
      let q := η (lower (openWire R r (fun _ => Equiv.refl (Fin 4))) b).2
      lower e (β b) = (l, q) ∨ lower e (β b) = (q, l))
    (hc : ∀ ρ, Connector (openPorts R r hR htri ρ) (openWire R r ρ)) :
    Connector (u ∘ σ) e := by
  let ρ₀ : Child r → Equiv.Perm (Fin 4) := fun _ => Equiv.refl (Fin 4)
  have hdistinct (b : Inner R r) :
      η (openWire R r ρ₀ b).1.1 ≠ η (openWire R r ρ₀ b).2.1 := by
    intro h
    exact hR b.1 (congrArg Subtype.val (η.injective h))
  let τ (b : Inner R r) : Equiv.Perm Bool :=
    if (e (β b)).1.1 = η (openWire R r ρ₀ b).1.1 then Equiv.refl Bool
    else Equiv.swap false true
  have hτ (b : Inner R r) (s : Bool) :
      (pinList u e (.inr (β b, τ b s))).1 =
        η (pinList (openPorts R r hR htri ρ₀) (openWire R r ρ₀) (.inr (b, s))).1 := by
    rcases he b with hb | hb
    · have h1 : (e (β b)).1.1 = η (openWire R r ρ₀ b).1.1 := congrArg Prod.fst hb
      have h2 : (e (β b)).2.1 = η (openWire R r ρ₀ b).2.1 := congrArg Prod.snd hb
      cases s <;> simp [τ, pinList, h1, h2]
    · have h1 : (e (β b)).1.1 = η (openWire R r ρ₀ b).2.1 := congrArg Prod.fst hb
      have h2 : (e (β b)).2.1 = η (openWire R r ρ₀ b).1.1 := congrArg Prod.snd hb
      have hne : (e (β b)).1.1 ≠ η (openWire R r ρ₀ b).1.1 := by
        rw [h1]
        exact (hdistinct b).symm
      have hswap : τ b = Equiv.swap false true := if_neg hne
      rw [hswap]
      cases s <;> simp [pinList, h1, h2]
  let edgeDom : Inner R r × Bool ≃ B × Bool :=
    ⟨fun z => (β z.1, τ z.1 z.2),
      fun z => (β.symm z.1, (τ (β.symm z.1)).symm z.2),
      by intro z; simp, by intro z; simp⟩
  let domain : (Fin 4 ⊕ Inner R r × Bool) ≃ (Fin 4 ⊕ B × Bool) :=
    Equiv.sumCongr σ edgeDom
  let canonical : (Fin 4 ⊕ Inner R r × Bool) ≃ (Child r × Fin 4) :=
    Equiv.ofBijective (pinList (openPorts R r hR htri ρ₀) (openWire R r ρ₀))
      (open_bijective R r hR htri ρ₀)
  let actual : (Fin 4 ⊕ B × Bool) ≃ (J × Fin 4) :=
    Equiv.ofBijective (pinList u e) hu
  let F : Child r × Fin 4 → J × Fin 4 :=
    fun z => actual (domain (canonical.symm z))
  have hpreserve (z : Fin 4 ⊕ Inner R r × Bool) :
      (actual (domain z)).1 = η (canonical z).1 := by
    rcases z with j | ⟨b, s⟩
    · exact hv j
    · exact hτ b s
  have hFfirst (i : Child r) (j : Fin 4) : (F (i, j)).1 = η i := by
    change (actual (domain (canonical.symm (i, j)))).1 = η i
    rw [hpreserve]
    simp
  let ρfun (i : Child r) (j : Fin 4) : Fin 4 := (F (i, j)).2
  have hρfun (i : Child r) : Function.Bijective (ρfun i) := by
    apply (Fintype.bijective_iff_injective_and_card (ρfun i)).2
    refine ⟨?_, rfl⟩
    intro j k hjk
    have hF : F (i, j) = F (i, k) :=
      Prod.ext ((hFfirst i j).trans (hFfirst i k).symm) hjk
    have ha := actual.injective hF
    have hd := domain.injective ha
    have hc := canonical.symm.injective hd
    exact congrArg Prod.snd hc
  let ρ (i : Child r) : Equiv.Perm (Fin 4) := Equiv.ofBijective (ρfun i) (hρfun i)
  have hFfull (p : Child r × Fin 4) : F p = (η p.1, ρ p.1 p.2) :=
    Prod.ext (hFfirst p.1 p.2) rfl
  have hFport (j : Fin 4) :
      F (openPorts R r hR htri ρ₀ j) = u (σ j) := by
    change actual (domain (canonical.symm (canonical (.inl j)))) = actual (.inl (σ j))
    rw [canonical.symm_apply_apply]
    rfl
  have hFedge (b : Inner R r) (s : Bool) :
      F (pinList (openPorts R r hR htri ρ₀) (openWire R r ρ₀) (.inr (b, s))) =
        pinList u e (.inr (β b, τ b s)) := by
    change actual (domain (canonical.symm (canonical (.inr (b, s))))) =
      actual (.inr (β b, τ b s))
    rw [canonical.symm_apply_apply]
    rfl
  apply (hc ρ).transfer η β
  · intro j
    change u (σ j) = (η (openPorts R r hR htri ρ j).1, (openPorts R r hR htri ρ j).2)
    rw [← hFport j, hFfull]
    rfl
  · intro b
    dsimp only
    rcases he b with hb | hb
    · left
      have h1 : (e (β b)).1.1 = η (openWire R r ρ₀ b).1.1 := congrArg Prod.fst hb
      have h₀ := hFedge b false
      have h₁ := hFedge b true
      simp only [pinList, τ, h1, ↓reduceIte, Equiv.refl_apply, hFfull] at h₀ h₁
      exact (Prod.ext h₀ h₁).symm
    · right
      have h1 : (e (β b)).1.1 = η (openWire R r ρ₀ b).2.1 := congrArg Prod.fst hb
      have hne : (e (β b)).1.1 ≠ η (openWire R r ρ₀ b).1.1 := by
        rw [h1]
        exact (hdistinct b).symm
      have h₀ := hFedge b false
      have h₁ := hFedge b true
      simp only [pinList, τ, hne, ↓reduceIte, Equiv.swap_apply_left,
        Equiv.swap_apply_right, hFfull] at h₀ h₁
      exact (Prod.ext h₁ h₀).symm

#print axioms transfer_ports

end
end CutParityLaw.Triangles
