import LinkPaths.ColorSets

/-!
# Coordinate all groups after several replacements

Keep each pair of sets inside its own piece. The external
groups can then use edges from different pieces.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {E W J I : Type} [DecidableEq E] [DecidableEq W] {k : ℕ}
    {R : (E → Fin k) → Prop}

private theorem restrict_rule {A : J × Bool → Finset E} {c : W → Fin k}
    {B : I × Bool → Finset W}
    (h : ∀ z, (∀ i, Set.InjOn z (A i)) →
      (∀ j, k ≤ (A (j,false)).card + (A (j,true)).card →
        (A (j,false) ∪ A (j,true)).image z = univ) → R z)
    (u : E → W) (hu : Function.Injective u)
    (f : J → I) (hf : ∀ j b, B (f j,b) = (A (j,b)).image u)
    (hi : ∀ i, Set.InjOn c (B i))
    (hc : ∀ i, k ≤ (B (i,false)).card + (B (i,true)).card →
        (B (i,false) ∪ B (i,true)).image c = univ) :
    R (c ∘ u) := by
  apply h
  · rintro ⟨j,b⟩ e he e' he' hh
    have ht := hi (f j,b)
    rw [hf] at ht
    exact hu (ht (mem_image_of_mem u he) (mem_image_of_mem u he') hh)
  intro j hj
  have ht := hc (f j)
  rw [hf,hf,card_image_of_injective _ hu,card_image_of_injective _ hu,← image_union,
    image_image] at ht
  exact ht hj

variable {B : Type} [Fintype B] [DecidableEq B]
    {F : B → Type} [∀ i, DecidableEq (F i)]
    {S : ∀ i, (F i → Fin k) → Prop} {T : (Sigma F ⊕ E → Fin k) → Prop}

/-- The same rule applies to a union of pieces. Each piece has its
own label test. One external group can use several pieces. -/
theorem SlotRule.join (H : SlotRule R) (hs : ∀ i, SlotRule (S i))
    (h : ∀ z, R (z ∘ Sum.inr) →
      (∀ i, S i (fun e => z (.inl ⟨i,e⟩))) → T z) : SlotRule T := by
  obtain ⟨J,hJ,A,ha,hd,hR⟩ := H
  choose K hK C hc he hS using hs
  letI : ∀ i, Fintype (K i) := hK
  let L : (Sigma K ⊕ J) × Bool → Finset (Sigma F ⊕ E)
    | (.inl ⟨i,j⟩,b) => (C i (j,b)).image fun e => .inl ⟨i,e⟩
    | (.inr j,b) => (A (j,b)).image Sum.inr
  refine ⟨Sigma K ⊕ J,inferInstance,L,?_,?_,?_⟩
  · rintro ⟨(⟨i,j⟩|j),b⟩
    · exact card_image_le.trans (hc i _)
    exact card_image_le.trans (ha _)
  · rintro ⟨(⟨i,j⟩|j),b⟩ ⟨(⟨u,v⟩|v),d⟩ e hu hv <;>
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu <;> obtain ⟨y,hy,hxy⟩ := mem_image.mp hv
    · have hu : u = i := congrArg Sigma.fst (Sum.inl.inj hxy)
      subst u
      obtain rfl : y = x := by simpa using hxy
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (he i _ _ _ hx hy)
      rfl
    · contradiction
    · contradiction
    obtain rfl := Sum.inr.inj hxy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hd _ _ _ hx hy)
    rfl
  intro z hi ht
  refine h z (restrict_rule (A := A) hR Sum.inr Sum.inr_injective Sum.inr
    (fun _ _ => rfl) hi ht) ?_
  intro i
  exact restrict_rule (A := C i) (hS i) (fun e => .inl ⟨i,e⟩) (by intro a b; simp)
    (fun j => .inl ⟨i,j⟩) (fun _ _ => rfl) hi ht

#print axioms SlotRule.join

variable {V : B → Type} [∀ i, Fintype (F i)]
    {g : ∀ i, F i → V i × V i} {p : ∀ i, F i → Fin k}
    {M : ∀ i, Finset (F i)} {Z : J → Finset (Sigma F)}

/-- In each graph partition the edges into k connected spanning
classes. Up to k+1 marks per graph can belong to arbitrary disjoint
groups of size at most k across the graphs. All groups have distinct
colors on their members in one simultaneous choice of partitions. -/
theorem many_pieces (hk : 0 < k)
    (hp : ∀ i j, Connected (g i) (univ.filter fun e => p i e = j))
    (hm : ∀ i, (M i).card ≤ k+1)
    (hz : ∀ j, (Z j).card ≤ k)
    (hd : ∀ i j, ∀ e ∈ Z i, e ∈ Z j → i = j)
    (hs : ∀ j, ∀ e ∈ Z j, e.2 ∈ M e.1) :
    ∃ q : ∀ i, F i → Fin k,
      (∀ i j, Connected (g i) (univ.filter fun e => q i e = j)) ∧
      ∀ j, Set.InjOn (fun e : Sigma F => q e.1 e.2) (Z j) := by
  have h₀ : SlotRule (fun _ : Empty → Fin k => True) :=
    SlotRule.one (M := ∅) (by simp) (fun _ _ => trivial)
  let L i (z : F i → Fin k) := ∃ q : F i → Fin k,
    (∀ j, Connected (g i) (univ.filter fun e => q e = j)) ∧ ∀ e ∈ M i, q e = z e
  have h : SlotRule (fun z : Sigma F ⊕ Empty → Fin k =>
      ∀ i, L i (fun e => z (.inl ⟨i,e⟩))) :=
    h₀.join (S := L) (fun i => slot_connected (hp i) (hm i)) (fun _ _ h => h)
  let U (j) : Finset (Sigma F ⊕ Empty) := (Z j).image Sum.inl
  have hu : ∀ i j, ∀ e ∈ U i, e ∈ U j → i = j := by
    intro i j e hi hj
    obtain ⟨u,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hy,h⟩ := mem_image.mp hj
    obtain rfl := Sum.inl.inj h
    exact hd _ _ _ hx hy
  obtain ⟨z,hz',hi⟩ := h.simultaneous hk (fun i => card_image_le.trans (hz i)) hu
  choose q hq he using hz'
  refine ⟨q,hq,?_⟩
  intro j x hx y hy ht
  refine Sum.inl.inj (hi j (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ?_)
  exact (he _ _ (hs _ _ hx)).symm.trans (ht.trans (he _ _ (hs _ _ hy)))

#print axioms many_pieces

end
end RailBridge.Precolor
