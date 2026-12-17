import ArcConnection
import ArcOwnership

namespace TourDecomposition
open Finset

variable {V : Type*} [DecidableEq V]
local notation "Graph" => Finset (V × V)
local notation "PortPair" => Finset V × Finset V

/-- No two arcs have the same source or the same target. -/
def partialCover (G : Graph) : Prop :=
  Set.InjOn Prod.fst (↑G : Set (V × V)) ∧ Set.InjOn Prod.snd (↑G : Set (V × V))

def separate (G H : Graph) : Prop :=
  Disjoint (sources G) (sources H) ∧ Disjoint (targets G) (targets H)

noncomputable def price (c : V → V → ℝ) (G : Graph) := ∑ e ∈ G, c e.1 e.2

variable {G H J : Finset (V × V)}

theorem src_mem {e : V × V} (he : e ∈ G) : e.1 ∈ sources G :=
  mem_image_of_mem _ he

theorem tgt_mem {e : V × V} (he : e ∈ G) : e.2 ∈ targets G :=
  mem_image_of_mem _ he

theorem separate.disjoint (h : separate G H) : Disjoint G H :=
  disjoint_left.mpr fun _ hg hh => disjoint_left.mp h.1 (src_mem hg) (src_mem hh)

theorem separate.symm (h : separate G H) : separate H G := ⟨h.1.symm,h.2.symm⟩

@[simp] theorem sources_union (G H : Graph) : sources (G ∪ H) = sources G ∪ sources H :=
  image_union _ _

@[simp] theorem targets_union (G H : Graph) : targets (G ∪ H) = targets G ∪ targets H :=
  image_union _ _

theorem separate_union : separate G (H ∪ J) ↔ separate G H ∧ separate G J := by
  simp only [separate,sources_union,targets_union,disjoint_union_right]
  tauto

theorem price_union (c : V → V → ℝ) (h : separate G H) :
    price c (G ∪ H) = price c G + price c H := sum_union h.disjoint

omit [DecidableEq V] in
theorem partialCover.mono (hg : partialCover G) (hs : H ⊆ G) : partialCover H :=
  ⟨hg.1.mono hs,hg.2.mono hs⟩

theorem partialCover.join (hg : partialCover G) (hh : partialCover H) (hs : separate G H) :
    partialCover (G ∪ H) := by
  have h (f : V × V → V) (hi : Set.InjOn f (↑G : Set (V × V)))
      (hj : Set.InjOn f (↑H : Set (V × V))) (hd : Disjoint (G.image f) (H.image f)) :
      Set.InjOn f (↑(G ∪ H) : Set (V × V)) := by
    intro a ha b hb he
    rcases mem_union.mp ha with h₁|h₁ <;> rcases mem_union.mp hb with h₂|h₂
    · exact hi h₁ h₂ he
    · exact (disjoint_left.mp hd (mem_image_of_mem f h₁) (he.symm ▸ mem_image_of_mem f h₂)).elim
    · exact (disjoint_left.mp hd (mem_image_of_mem f h₂) (he ▸ mem_image_of_mem f h₁)).elim
    · exact hj h₁ h₂ he
  exact ⟨h _ hg.1 hh.1 hs.1,h _ hg.2 hh.2 hs.2⟩

/-- The anchor keeps one component available at the root. -/
def boundary (r : V) (p : PortPair) := insert r (p.1 ∪ p.2)

noncomputable def state (r : V) (C : Finset V) (G : Graph) :=
  (ports C G, signature (boundary r (ports C G)) G)

private theorem border (r : V) (C : Finset V) (G : Graph) :
    ∀ e ∈ G, (e.1 ∈ C ∨ e.1 ∈ boundary r (ports C G)) ∧
      (e.2 ∈ C ∨ e.2 ∈ boundary r (ports C G)) := by
  intro e he
  have h₁ := src_mem he
  have h₂ := tgt_mem he
  simp only [boundary,ports,mem_insert,mem_union,mem_sdiff]
  tauto

private theorem exterior (r : V) (C : Finset V) (hs : separate G H) :
    ∀ e ∈ H, (e.1 ∉ C ∨ e.1 ∈ boundary r (ports C G)) ∧
      (e.2 ∉ C ∨ e.2 ∈ boundary r (ports C G)) := by
  intro e he
  have hs₁ := disjoint_left.mp hs.1.symm (src_mem he)
  have hs₂ := disjoint_left.mp hs.2.symm (tgt_mem he)
  simp only [boundary,ports,mem_insert,mem_union,mem_sdiff]
  tauto

/-- Eligible graphs have the specified ports and no closed component
that the rest of the tour cannot reach. -/
noncomputable def eligible (r : V) (C : Finset V) (A : Finset PortPair) (R : Finset Graph) :
    Finset Graph := by
  classical
  exact R.filter fun G => partialCover G ∧ ports C G ∈ A ∧ live C (boundary r (ports C G)) G

private theorem has_least (c : V → V → ℝ) (r : V) (C : Finset V) (S : Finset Graph)
    (k : ↥(S.image (state r C))) :
    ∃ G ∈ S, state r C G = k.val ∧
      ∀ H ∈ S, state r C H = k.val → price c G ≤ price c H := by
  obtain ⟨G,hg,hk⟩ := mem_image.mp k.property
  let T := S.filter fun H => state r C H = k.val
  obtain ⟨J,hj,ho⟩ := exists_min_image T (price c) ⟨G,mem_filter.mpr ⟨hg,hk⟩⟩
  exact ⟨J,(mem_filter.mp hj).1,(mem_filter.mp hj).2,fun H h he => ho H (mem_filter.mpr ⟨h,he⟩)⟩

/-- Keep one minimum for each pair of port sets and connectivity signature. -/
noncomputable def retain (c : V → V → ℝ) (r : V) (C : Finset V)
    (A : Finset PortPair) (R : Finset Graph) : Finset Graph :=
  let S := eligible r C A R
  (S.image (state r C)).attach.image fun k => (has_least c r C S k).choose

theorem retain_spec {c : V → V → ℝ} {r : V} {C : Finset V} {A : Finset PortPair}
    {R : Finset Graph} (h : G ∈ retain c r C A R) :
    G ∈ R ∧ partialCover G ∧ ports C G ∈ A ∧ live C (boundary r (ports C G)) G := by
  classical
  obtain ⟨k,_,rfl⟩ := mem_image.mp h
  exact mem_filter.mp (has_least c r C (eligible r C A R) k).choose_spec.1

/-- Each extension by an exterior graph survives the minimum selection. -/
theorem retain_complete (c : V → V → ℝ) (r : V) (C : Finset V)
    (A : Finset PortPair) (R : Finset Graph) (hg : G ∈ R) (hv : partialCover G)
    (hp : ports C G ∈ A) (hs : separate G H) (hc : connected (G ∪ H)) :
    ∃ J ∈ retain c r C A R, sources J = sources G ∧ targets J = targets G ∧
      price c J ≤ price c G ∧ connected (J ∪ H) := by
  classical
  let S := eligible r C A R
  have hB : (boundary r (ports C G)).Nonempty := insert_nonempty _ _
  have hG := border r C G
  have hH := exterior r C hs
  have hi : G ∈ S := mem_filter.mpr ⟨hg,hv,hp,live_of_connected hc hB hG hH⟩
  let k : ↥(S.image (state r C)) := ⟨state r C G,mem_image_of_mem _ hi⟩
  let J := (has_least c r C S k).choose
  obtain ⟨hj,he,hm⟩ := (has_least c r C S k).choose_spec
  change state r C J = state r C G at he
  have hport : ports C J = ports C G := congrArg Prod.fst he
  have hsig : signature (boundary r (ports C J)) J = signature (boundary r (ports C G)) G :=
    congrArg Prod.snd he
  have hl : live C (boundary r (ports C J)) J := (mem_filter.mp hj).2.2.2
  rw [hport] at hsig hl
  refine ⟨J,mem_image.mpr ⟨k,mem_attach _ _,rfl⟩,?_,?_,hm _ hi rfl,
    replace_connected hc hl hsig.symm hB hG hH⟩
  · rw [sources_eq C J,sources_eq C G,hport]
  · rw [targets_eq C J,targets_eq C G,hport]

theorem retain_card (c : V → V → ℝ) (r : V) (C : Finset V)
    (A : Finset PortPair) (R : Finset Graph) (w : ℕ)
    (hw : ∀ p ∈ A, p.1.card ≤ w ∧ p.2.card ≤ w) :
    (retain c r C A R).card ≤ A.card * (2*w+1)^(2*w+1) := by
  classical
  let S := eligible r C A R
  let rows := fun p : PortPair => (signatures (boundary r p)).image fun s => (p,s)
  have hs : S.image (state r C) ⊆ A.biUnion rows := by
    intro k hk
    obtain ⟨G,hg,rfl⟩ := mem_image.mp hk
    exact mem_biUnion.mpr ⟨ports C G,(mem_filter.mp hg).2.2.1,mem_image_of_mem _
      (signature_mem_signatures _ G)⟩
  unfold retain
  refine card_image_le.trans ?_
  rw [card_attach]
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ _ ?_).trans (by rw [smul_eq_mul])
  intro p hp
  have h := hw p hp
  have hb : (boundary r p).card ≤ 2*w+1 :=
    (card_insert_le _ _).trans (by have := card_union_le p.1 p.2; omega)
  exact card_image_le.trans ((signatures_card _).trans ((Nat.pow_le_pow_left hb _).trans
    (Nat.pow_le_pow_right (by omega) hb)))

#print axioms retain_complete
#print axioms retain_card
end TourDecomposition
