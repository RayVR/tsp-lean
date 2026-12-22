import IndependentTriple
import ChargeAverage
import TwoLive

/-!
# The edge rank of a mixture of four triples

Select one of the four root edges with equal probability.
Use the root as the first vertex for the split sum.
Use its neighbor as the first vertex for the median.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {e : Fin 4 → E}
    {A B : Option V → E} {s t : Option V} {x : Fin 3 → E → Bool}

omit [Fintype V] [DecidableEq E] in
theorem IndependentTriple.last (h : IndependentTriple g s t A B x)
    (ha : A t ∈ star g t) (hb : B t ∈ star g t)
    {i} (hi : x i (A t) = x i (B t)) :
    ∀ d ∈ star g t, x i d = x i (A t) := by
  obtain ⟨k,c,hk⟩ := h.mono
  have hki : i = k := xor_unique_agreement h.xor_eq (h.mark t) hi
    ((hk (A t) ha).trans (hk (B t) hb).symm)
  subst i
  exact fun d hd => (hk d hd).trans (hk (A t) ha).symm

omit [Fintype V] [DecidableEq E] in
theorem IndependentTriple.upper (h : IndependentTriple g s t A B x) (d f : E) :
    sep (fun _ => 1/3) x d f ≤ 2/3 := by
  rw [three_sep h.xor_eq]
  split <;> norm_num

omit [Fintype V] [DecidableEq E] in
theorem IndependentTriple.exact (h : IndependentTriple g s t A B x) (v : Option V) :
    sep (fun _ => 1/3) x (A v) (B v) = 2/3 := by
  rw [three_sep h.xor_eq,if_neg]
  exact not_and_or.mpr (h.mark v)

omit [Fintype V] in
private theorem unique_root (he : Ports g e) (h : IndependentTriple g s t A B x)
    (ha : A none ∈ star g none) (hb : B none ∈ star g none) :
    ∀ i k c d, (∀ j, x i (e j) = c) → (∀ j, x k (e j) = d) → i = k := by
  rw [← he.2] at ha hb
  obtain ⟨u,_,hu⟩ := mem_image.mp ha
  obtain ⟨v,_,hv⟩ := mem_image.mp hb
  intro i k c d hi hk
  exact xor_unique_agreement h.xor_eq (h.mark none)
    (by rw [← hu,← hv,hi,hi]) (by rw [← hu,← hv,hk,hk])

variable {b : Fin 4 → V} {S T : Fin 4 → Option V} {X : Fin 4 → Fin 3 → E → Bool}

theorem charge_edge [Nontrivial V] (hg : Quartic g) (he : Ports g e) (h6 : SixCuts g)
    (hb : ∀ j, g (e j) = (none,some (b j)) ∨ g (e j) = (some (b j),none))
    (hor : ∀ j, S j = none ∧ T j = some (b j) ∨ S j = some (b j) ∧ T j = none)
    (ha : A none ∈ star g none) (hd : B none ∈ star g none)
    (h : ∀ j, IndependentTriple g (S j) (T j) A B (X j)) (r : V) :
    EdgeRank (interior g r) (fun _ : Σ _ : Fin 4, Fin 3 => (1/3)/4)
      (fun t => X t.1 t.2) := by
  apply port_mixture_of_count (b := b) (I := fun _ => Fin 3) (p := fun _ _ => 1/3)
    (x := X) hg h6
  intro j J _ _ l f hl hf
  have hr (hne : S j ≠ none) : ∃ i c, ∀ d ∈ star g none, X j i d = c := by
    have ht := ((hor j).resolve_left (fun h' => hne h'.1)).2
    rw [← ht]
    exact (h j).mono
  exact charge_average hg he hb (h j).even (h j).xor_eq (h j).labels
    (unique_root he (h j) ha hd) (h j).live hr ((hor j).imp And.left And.left) hl hf

#print axioms charge_edge

end
end RailBridge.Paired
