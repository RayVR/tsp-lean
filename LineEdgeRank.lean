import CornerRank
import RootConnector

/-!
# The two color classes of an open cubic line graph

The partition estimate uses only internal edges.
A reversal of all bits for the same matching gives the estimate for the other color.
-/

namespace CutParityLaw.Triangles
open Finset RailBridge RailBridge.Paired RailBridge.Subdivision
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (Option V × Bool)} {k : ℕ}
    {D : Fin (3*k) → Finset (Option V)}

/-- Replace each deleted root edge with a loop at the selected vertex. -/
theorem two_color_rank (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : Option V × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hsize : 3 < Fintype.card (Option V))
    (hk : 0 < k) (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (s : Fin 3) (r : V) :
    EdgeRank (interior (edge R) r) law
      (fun x : Fin (3*k) × (Option V → Bool) => rootBit R (D x.1) none s x.2) := by
  let flip := fun x : Fin (3*k) × (Option V → Bool) => (x.1,fun i => !x.2 i)
  have hf : Function.Involutive flip := fun x => by simp [flip]
  apply edge_rank_of_flip (Function.Involutive.toPerm flip hf) (fun _ => rfl)
    (fun x p => root_compl x.2 p)
  intro P f h
  let J := Child (none : Option V)
  let L : J → V := fun j => j.val.getD r
  let c : V → J := fun i => ⟨some i,by simp⟩
  have hc : Function.Injective c := fun i j he => Option.some.inj (congrArg Subtype.val he)
  have hl : univ.image L = univ := by
    exact eq_univ_of_forall (fun i => mem_image.mpr ⟨c i,mem_univ _,rfl⟩)
  let P' := univ.filter fun b : Inner R none => b.val ∈ P
  have hn : P'.card ≤ P.card := card_le_card_of_injOn Subtype.val
    (fun _ h' => (mem_filter.mp h').2) Subtype.val_injective.injOn
  let F := fun i => c ∘ f i ∘ L
  have heq (i) : (univ.image (F i)).card = (univ.image (f i)).card := by
    unfold F
    rw [← image_image,← image_image,hl,card_image_of_injective _ hc]
  have he (i : Fin (3*k) × (Option V → Bool)) (b : Inner R none)
      (hb : b ∈ univ.filter (fun d : Inner R none => rootBit R (D i.1) none s i.2 d.val = true)
        ∨ b ∉ P') :
      F i (lower (openWire R none (fun _ => Equiv.refl _)) b).1 =
      F i (lower (openWire R none (fun _ => Equiv.refl _)) b).2 := by
    have hx := h i b.val (by
      rcases hb with h₁|h₁
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h₁).2⟩)
      · exact Or.inr (fun h₂ => h₁ (mem_filter.mpr ⟨mem_univ _,h₂⟩)))
    have h1 := b.2.1
    have h2 := b.2.2
    apply congrArg c
    change f i (b.val.1.getD r) = f i ((R b.val).1.getD r)
    rcases e₁ : b.val.1 with _|v <;> rcases e₂ : (R b.val).1 with _|w <;>
      simp [edge,Paired.interior,e₁,e₂] at h1 h2 hx ⊢
    exact hx
  have hd' := open_rank R none hR htri h3 (fun _ => Equiv.refl _) hsize hk hd hfreq s
    Prod.snd (fun _ => rfl) P' F he
  simp_rw [heq] at hd'
  refine hd'.trans ?_
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by norm_num)

#print axioms two_color_rank
end
end CutParityLaw.Triangles
