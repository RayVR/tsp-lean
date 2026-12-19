import BridgeLaminar
import LaminarColors

/-!
# Three deletion choices that preserve connectivity after one more deletion

Start with a connected edge set that includes each two-edge cut. Color the other edges.
After the loss of one color each cut has two or more edges.
-/

namespace RailBridge

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : E → V × V}

omit [Fintype E] [DecidableEq E] in
private theorem rooted_side (r : V) (g : V → Bool) :
    ∃ A : Finset V, r ∉ A ∧ ∀ e, across d A e ↔ g (d e).1 ≠ g (d e).2 := by
  refine ⟨univ.filter fun i => g i ≠ g r,by simp,fun e => ?_⟩
  cases hr : g r <;> cases hx : g (d e).1 <;> cases hy : g (d e).2 <;>
    simp [across,hr,hx,hy]

/-- Delete one color from the complement of the connected set. -/
theorem bridge_colors [Nonempty V] (T : Finset E) (hc : Connected d T)
    (h3 : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      (T.filter fun i => g (d i).1 ≠ g (d i).2).card = 1 →
      3 ≤ (univ.filter fun e => g (d e).1 ≠ g (d e).2).card) :
    ∃ c : E → Fin 3, ∀ a, ∀ K : Finset E, (∀ e, e ∈ T ∨ c e ≠ a → e ∈ K) →
      ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
        2 ≤ (K.filter fun e => g (d e).1 ≠ g (d e).2).card := by
  classical
  obtain ⟨r⟩ := ‹Nonempty V›
  let F := univ.filter fun A : Finset V => r ∉ A ∧ (T.filter fun i => across d A i).card = 1
  have hf : RootedClusters.Laminar F := by
    intro A hA B hB
    obtain ⟨_,ha,h1⟩ := mem_filter.mp hA
    obtain ⟨_,hb,h2⟩ := mem_filter.mp hB
    apply bridge_laminar d T hc r A B ha hb
    · simpa only [across,bne_iff_ne] using h1
    · simpa only [across,bne_iff_ne] using h2
  obtain ⟨c,hc'⟩ := laminar_colors hf d Tᶜ
  refine ⟨c,?_⟩
  intro a K hk g hg
  let p := fun e => g (d e).1 ≠ g (d e).2
  have hp : (T.filter p).Nonempty := by
    by_contra hn
    obtain ⟨i,j,hij⟩ := hg
    exact hij (hc g (fun e he => Classical.byContradiction fun h =>
      hn ⟨e,mem_filter.mpr ⟨he,h⟩⟩) i j)
  have htk : T.filter p ⊆ K.filter p := filter_subset_filter _ (fun e h => hk e (.inl h))
  by_contra! hsmall
  have h1 : (T.filter p).card = 1 := by
    have := card_pos.mpr hp
    have := card_le_card htk
    change (K.filter p).card < 2 at hsmall
    omega
  have heq : T.filter p = K.filter p := eq_of_subset_of_card_le htk (by
    change (K.filter p).card < 2 at hsmall
    omega)
  obtain ⟨A,ha,hx⟩ := rooted_side (d := d) r g
  have hfilt (L : Finset E) : (L.filter fun i => across d A i) = L.filter p := by
    ext i
    simp only [mem_filter,hx,p]
  have hA : A ∈ F := mem_filter.mpr ⟨mem_univ _,ha,by rw [hfilt,h1]⟩
  have hmono (i) (hi : i ∈ Tᶜ) (h : across d A i) : c i = a := by
    by_contra hn
    have hi' : i ∈ K.filter p := mem_filter.mpr ⟨hk i (.inr hn),(hx i).mp h⟩
    rw [← heq] at hi'
    exact (mem_compl.mp hi) (mem_filter.mp hi').1
  have hlow := hc' A hA a hmono
  rw [hfilt] at hlow
  have hsum : (univ.filter p).card = (T.filter p).card + (Tᶜ.filter p).card := by
    have h : T.filter p ∪ Tᶜ.filter p = univ.filter p := by
      rw [← filter_union,union_compl]
    rw [← h,card_union_of_disjoint]
    exact disjoint_left.mpr fun i hi hi' => (mem_compl.mp (mem_filter.mp hi').1)
      (mem_filter.mp hi).1
  have ht : 3 ≤ (univ.filter p).card := h3 g hg h1
  omega

#print axioms bridge_colors
end RailBridge
