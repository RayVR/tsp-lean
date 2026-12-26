import TransferPorts
import RootRegular
import SmallDegreeConnector

/-!
# Port permutations from equal cuts

Equal shore cuts give the same number of internal edges between each pair of children.
Equal shore cuts also give the same number of root incidences at each child.
Fiber equivalences then give the edge bijection and the root permutation for `transfer_ports`.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge

noncomputable section

private theorem outlet_not_add_root {V E : Type} [Fintype E]
    (g : E → V × V) (a : Fin 4 → V) (f : V → Bool) :
    outlet g a (fun v => !f v) + 2 * (∑ j : Fin 4, (f (a j)).toNat) =
      outlet g a f + 4 := by
  unfold outlet crossing
  dsimp only
  have hcross :
      (∑ e : E, if (!f (g e).1) ≠ (!f (g e).2) then 1 else 0) =
        ∑ e : E, if f (g e).1 ≠ f (g e).2 then 1 else 0 := by
    apply sum_congr rfl
    intro e _
    cases f (g e).1 <;> cases f (g e).2 <;> rfl
  have hroot :
      (∑ j : Fin 4, (!f (a j)).toNat) + (∑ j : Fin 4, (f (a j)).toNat) = 4 := by
    rw [← sum_add_distrib]
    have hbit (b : Bool) : (!b).toNat + b.toNat = 1 := by cases b <;> rfl
    simp [hbit]
  rw [hcross]
  omega

private def fiberEquiv {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (p : α → γ) (q : β → γ)
    (hcard : ∀ c, (univ.filter fun a => p a = c).card =
      (univ.filter fun b => q b = c).card) (c : γ) :
    {a : α // p a = c} ≃ {b : β // q b = c} :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using hcard c)

private def equivOfFiberCard {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (p : α → γ) (q : β → γ)
    (hcard : ∀ c, (univ.filter fun a => p a = c).card =
      (univ.filter fun b => q b = c).card) : α ≃ β :=
  (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight (fiberEquiv p q hcard)).trans
      (Equiv.sigmaFiberEquiv q))

private theorem equivOfFiberCard_apply {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (p : α → γ) (q : β → γ)
    (hcard : ∀ c, (univ.filter fun a => p a = c).card =
      (univ.filter fun b => q b = c).card) (a : α) :
    q (equivOfFiberCard p q hcard a) = p a := by
  simp only [equivOfFiberCard, Equiv.trans_apply, Equiv.sigmaFiberEquiv_symm_apply_fst,
    Equiv.sigmaFiberEquiv_apply, Equiv.sigmaCongrRight_apply]
  exact (fiberEquiv p q hcard (p a) ⟨a, rfl⟩).2

/-- The cut sizes determine the root attachments and all unordered
internal edges. Parallel copies have a common bijection. -/
theorem match_cuts {I J B D : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype D]
    [DecidableEq I] [DecidableEq J]
    (η : I ≃ J)
    {u₀ : Fin 4 → I × Fin 4} {e₀ : D → (I × Fin 4) × (I × Fin 4)}
    {u : Fin 4 → J × Fin 4} {e : B → (J × Fin 4) × (J × Fin 4)}
    (hu₀ : Function.Bijective (pinList u₀ e₀))
    (hreg₀ : RegularShore (lower e₀) (Prod.fst ∘ u₀))
    (hu : Function.Bijective (pinList u e))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hall : ∀ f : J → Bool, outlet (lower e) (Prod.fst ∘ u) f =
      outlet (lower e₀) (Prod.fst ∘ u₀) (f ∘ η)) :
    ∃ (σ : Equiv.Perm (Fin 4)) (β : D ≃ B),
      (∀ j, (u (σ j)).1 = η (u₀ j).1) ∧
      ∀ b, let l := η (lower e₀ b).1
           let q := η (lower e₀ b).2
           lower e (β b) = (l,q) ∨ lower e (β b) = (q,l) := by
  let P := {S : Finset J // S.card = 2}
  let pair₀ : D → P := fun b =>
    ⟨{η (e₀ b).1.1, η (e₀ b).2.1}, card_pair (η.injective.ne (hreg₀.loopless b))⟩
  let pair : B → P := fun b =>
    ⟨{(e b).1.1, (e b).2.1}, card_pair (hreg.loopless b)⟩
  have hpairCard (S : P) :
      (univ.filter fun b : D => pair₀ b = S).card =
        (univ.filter fun b : B => pair b = S).card := by
    let S₀ : Finset (I) := S.1.map η.symm.toEmbedding
    have hS₀card : S₀.card = S.1.card := by
      simp [S₀]
    have hmem (i : I) : i ∈ S₀ ↔ η i ∈ S.1 := by
      simp [S₀]
    have hf : (fun x : J => decide (x ∈ S.1)) ∘ η =
        fun i : I => decide (i ∈ S₀) := by
      funext i
      simp [hmem]
    have hout : outlet (lower e) (Prod.fst ∘ u) (fun x : J => decide (x ∈ S.1)) =
        outlet (lower e₀) (Prod.fst ∘ u₀) (fun i : I => decide (i ∈ S₀)) := by
      rw [← hf]
      exact hall (fun x : J => decide (x ∈ S.1))
    have hid := outlet_add_internal hu S.1
    have hid₀ := outlet_add_internal hu₀ S₀
    have hinner :
        (univ.filter fun b : D => (e₀ b).1.1 ∈ S₀ ∧ (e₀ b).2.1 ∈ S₀).card =
          (univ.filter fun b : B => (e b).1.1 ∈ S.1 ∧ (e b).2.1 ∈ S.1).card := by
      change outlet (lower e) (Prod.fst ∘ u) (fun x : J => decide (x ∈ S.1)) + _ = _ at hid
      change outlet (lower e₀) (Prod.fst ∘ u₀) (fun i : I => decide (i ∈ S₀)) + _ = _ at hid₀
      omega
    have hf₀ :
        (univ.filter fun b : D => pair₀ b = S) =
          univ.filter fun b : D => (e₀ b).1.1 ∈ S₀ ∧ (e₀ b).2.1 ∈ S₀ := by
      ext b
      simp only [mem_filter, mem_univ, true_and, Subtype.ext_iff, pair₀, hmem]
      constructor
      · intro h
        rw [← h]
        simp
      · rintro ⟨h1, h2⟩
        apply Subtype.ext
        apply eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [S.2]
          exact (pair₀ b).2.ge
    have hf₁ :
        (univ.filter fun b : B => pair b = S) =
          univ.filter fun b : B => (e b).1.1 ∈ S.1 ∧ (e b).2.1 ∈ S.1 := by
      ext b
      simp only [mem_filter, mem_univ, true_and, Subtype.ext_iff, pair]
      constructor
      · intro h
        rw [← h]
        simp
      · rintro ⟨h1, h2⟩
        apply Subtype.ext
        apply eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [S.2]
          exact (pair b).2.ge
    rw [hf₀, hf₁, hinner]
  let β : D ≃ B := equivOfFiberCard pair₀ pair hpairCard
  have hβ (b : D) : pair (β b) = pair₀ b :=
    equivOfFiberCard_apply pair₀ pair hpairCard b
  have he (b : D) :
      let l := η (lower e₀ b).1
      let q := η (lower e₀ b).2
      lower e (β b) = (l, q) ∨ lower e (β b) = (q, l) := by
    have hset : ({(e (β b)).1.1, (e (β b)).2.1} : Finset J) =
        {η (e₀ b).1.1, η (e₀ b).2.1} := congrArg Subtype.val (hβ b)
    have h1 : (e (β b)).1.1 = η (e₀ b).1.1 ∨ (e (β b)).1.1 = η (e₀ b).2.1 := by
      have hm : (e (β b)).1.1 ∈ ({(e (β b)).1.1, (e (β b)).2.1} : Finset J) := by simp
      rw [hset] at hm
      simpa using hm
    have h2 : (e (β b)).2.1 = η (e₀ b).1.1 ∨ (e (β b)).2.1 = η (e₀ b).2.1 := by
      have hm : (e (β b)).2.1 ∈ ({(e (β b)).1.1, (e (β b)).2.1} : Finset J) := by simp
      rw [hset] at hm
      simpa using hm
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hreg.loopless (β b) (h1.trans h2.symm)).elim
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
    · exact (hreg.loopless (β b) (h1.trans h2.symm)).elim
  have hrootCard (v : J) :
      (univ.filter fun j : Fin 4 => η (u₀ j).1 = v).card =
        (univ.filter fun j : Fin 4 => (u j).1 = v).card := by
    let f : J → Bool := fun x => decide (x = v)
    have h1 := outlet_not_add_root (lower e) (Prod.fst ∘ u) f
    have h0 := outlet_not_add_root (lower e₀) (Prod.fst ∘ u₀) (f ∘ η)
    have ha : outlet (lower e) (Prod.fst ∘ u) f =
        outlet (lower e₀) (Prod.fst ∘ u₀) (f ∘ η) := hall f
    have hna : outlet (lower e) (Prod.fst ∘ u) (fun x => !f x) =
        outlet (lower e₀) (Prod.fst ∘ u₀) (fun v => !(f ∘ η) v) := hall (fun x => !f x)
    have hsum :
        (∑ j : Fin 4, (f (η (u₀ j).1)).toNat) = ∑ j : Fin 4, (f (u j).1).toNat := by
      rw [ha, hna] at h1
      simp only [Function.comp_apply] at h1 h0
      omega
    have hleft :
        (univ.filter fun j : Fin 4 => η (u₀ j).1 = v).card =
          ∑ j : Fin 4, (f (η (u₀ j).1)).toNat := by
      rw [card_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : η (u₀ j).1 = v <;> simp [f, h]
    have hright :
        (univ.filter fun j : Fin 4 => (u j).1 = v).card =
          ∑ j : Fin 4, (f (u j).1).toNat := by
      rw [card_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : (u j).1 = v <;> simp [f, h]
    rw [hleft, hright, hsum]
  let σ : Equiv.Perm (Fin 4) :=
    equivOfFiberCard (fun j : Fin 4 => η (u₀ j).1) (fun j : Fin 4 => (u j).1) hrootCard
  have hv (j : Fin 4) : (u (σ j)).1 = η (u₀ j).1 :=
    equivOfFiberCard_apply (fun j : Fin 4 => η (u₀ j).1) (fun j : Fin 4 => (u j).1) hrootCard j
  exact ⟨σ,β,hv,he⟩

/-- One permutation preserves all input laws when the cuts agree. -/
theorem transfer_cuts {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq B]
    (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card)
    (η : Child r ≃ J)
    (u : Fin 4 → J × Fin 4) (e : B → (J × Fin 4) × (J × Fin 4))
    (hu : Function.Bijective (pinList u e))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hall : ∀ f : J → Bool,
      outlet (lower e) (Prod.fst ∘ u) f =
        outlet (lower (openWire R r (fun _ => Equiv.refl (Fin 4))))
          (Prod.fst ∘ openPorts R r hR htri (fun _ => Equiv.refl (Fin 4))) (f ∘ η)) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ k : Fin 3,
      (∀ ρ, HasRule (openPorts R r hR htri ρ) (openWire R r ρ) k) →
      HasRule (u ∘ σ) e k := by
  let ρ₀ : Child r → Equiv.Perm (Fin 4) := fun _ => Equiv.refl (Fin 4)
  let u₀ : Fin 4 → Child r × Fin 4 := openPorts R r hR htri ρ₀
  let e₀ : Inner R r → (Child r × Fin 4) × (Child r × Fin 4) := openWire R r ρ₀
  have hu₀ : Function.Bijective (pinList u₀ e₀) := open_bijective R r hR htri ρ₀
  have hreg₀ : RegularShore (lower e₀) (Prod.fst ∘ u₀) :=
    (open_regular R r hR htri h3 ρ₀).1
  obtain ⟨σ,β,hv,he⟩ := match_cuts η hu₀ hreg₀ hu hreg hall
  exact ⟨σ, fun _ hc => transfer_ports R r hR htri u e hu η β σ hv he hc⟩

#print axioms match_cuts

#print axioms transfer_cuts

end
end CutParityLaw.Triangles
