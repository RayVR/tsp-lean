import TreeAddresses
import TourPermutation

namespace TourDecomposition
open Finset TSPRealTours SelectedCutTours
variable {V : Type*} [DecidableEq V]

/-- The source vertices of an arc set. -/
def sources (G : Finset (V × V)) : Finset V := G.image Prod.fst

/-- The target vertices of an arc set. -/
def targets (G : Finset (V × V)) : Finset V := G.image Prod.snd

/-- The incoming and outgoing names of an arc subset. -/
def ports (C : Finset V) (G : Finset (V × V)) : Finset V × Finset V :=
  ((C \ targets G) ∪ (sources G \ C), (C \ sources G) ∪ (targets G \ C))

theorem sources_eq (C : Finset V) (G : Finset (V × V)) :
    sources G = (C \ (ports C G).2) ∪ ((ports C G).1 \ C) := by
  ext v
  simp only [ports, mem_union, mem_sdiff]
  tauto

theorem targets_eq (C : Finset V) (G : Finset (V × V)) :
    targets G = (C \ (ports C G).1) ∪ ((ports C G).2 \ C) := by
  ext v
  simp only [ports, mem_union, mem_sdiff]
  tauto

/-- Select the endpoint that pays for an arc. -/
def paysAt (f : V × V → V) (e : V × V) : V :=
  if f e = e.1 then e.2 else e.1

/-- The arcs that a cluster pays for. -/
def owned (f : V × V → V) (C : Finset V) (G : Finset (V × V)) : Finset (V × V) :=
  G.filter fun e => paysAt f e ∈ C

@[simp] theorem mem_owned {f : V × V → V} {C : Finset V} {G : Finset (V × V)}
    {e : V × V} : e ∈ owned f C G ↔ e ∈ G ∧ paysAt f e ∈ C :=
  mem_filter

theorem owned_union (f : V × V → V) (C E : Finset V) (G : Finset (V × V)) :
    owned f (C ∪ E) G = owned f C G ∪ owned f E G := by
  ext e
  simp only [owned, mem_filter, mem_union]
  tauto

theorem owned_univ [Fintype V] (f : V × V → V) (G : Finset (V × V)) :
    owned f univ G = G := by
  ext e
  simp [owned]

theorem owned_disjoint (f : V × V → V) {C E : Finset V} (h : Disjoint C E)
    (G : Finset (V × V)) : Disjoint (owned f C G) (owned f E G) := by
  rw [Finset.disjoint_left]
  intro e hc he
  exact Finset.disjoint_left.mp h (mem_owned.mp hc).2 (mem_owned.mp he).2

theorem owned_touches (f : V × V → V) (hf : ∀ e, f e = e.1 ∨ f e = e.2)
    (C : Finset V) (G : Finset (V × V)) {e : V × V} (he : e ∈ owned f C G) :
    e.1 ∈ C ∨ e.2 ∈ C := by
  have hp := (mem_owned.mp he).2
  unfold paysAt at hp
  rcases hf e with h|h
  · rw [if_pos h] at hp
    exact Or.inr hp
  · by_cases h₁ : f e = e.1
    · rw [if_pos h₁] at hp
      exact Or.inr hp
    · rw [if_neg h₁] at hp
      exact Or.inl hp

private theorem arc_sources [Fintype V] {r : V} {l : List V} (ht : IsTour r l) :
    sources (arcs r l r).toFinset = univ := by
  have hmap : (arcs r l r).map Prod.fst = r :: l := by
    unfold arcs
    exact List.map_fst_zip (by simp)
  ext v
  simp only [sources, mem_image, List.mem_toFinset, mem_univ, iff_true]
  have hv : v ∈ (arcs r l r).map Prod.fst := hmap.symm ▸ List.mem_cons.mpr (ht.2.2 v)
  obtain ⟨e,he,hv⟩ := List.mem_map.mp hv
  exact ⟨e,he,hv⟩

private theorem arc_targets [Fintype V] {r : V} {l : List V} (ht : IsTour r l) :
    targets (arcs r l r).toFinset = univ := by
  have hmap : (arcs r l r).map Prod.snd = l ++ [r] := by
    unfold arcs
    exact List.map_snd_zip (by simp)
  ext v
  simp only [targets, mem_image, List.mem_toFinset, mem_univ, iff_true]
  have hv : v ∈ (arcs r l r).map Prod.snd := hmap.symm ▸ (by simpa [or_comm] using ht.2.2 v)
  obtain ⟨e,he,hv⟩ := List.mem_map.mp hv
  exact ⟨e,he,hv⟩

private theorem arc_unique_source {r : V} {l : List V} (ht : IsTour r l)
    {e q : V × V} (he : e ∈ (arcs r l r).toFinset)
    (hq : q ∈ (arcs r l r).toFinset) (h : e.1 = q.1) : e = q :=
  List.inj_on_of_nodup_map (arcs_nodup ht).1
    (List.mem_toFinset.mp he) (List.mem_toFinset.mp hq) h

private theorem arc_unique_target {r : V} {l : List V} (ht : IsTour r l)
    {e q : V × V} (he : e ∈ (arcs r l r).toFinset)
    (hq : q ∈ (arcs r l r).toFinset) (h : e.2 = q.2) : e = q :=
  List.inj_on_of_nodup_map (arcs_nodup ht).2
    (List.mem_toFinset.mp he) (List.mem_toFinset.mp hq) h

private theorem image_entries_true (f : V × V → V)
    [Fintype V]
    (hf : ∀ e, f e = e.1 ∨ f e = e.2) (C : Finset V)
    {r : V} {l : List V} (ht : IsTour r l) :
    (ports C (owned f C (arcs r l r).toFinset)).1 =
      (entries (fun v => decide (v ∈ C)) r l).image f := by
  let A := (arcs r l r).toFinset
  ext v
  simp only [ports, sources, targets, mem_union, mem_sdiff, mem_image]
  constructor
  · rintro (⟨hvC,hvT⟩|⟨⟨e,he,hv⟩,hvT⟩)
    · have hvA : v ∈ targets A := by rw [arc_targets ht]; simp
      obtain ⟨e,he,hv⟩ := mem_image.mp hvA
      subst v
      have hn : e ∉ owned f C A := by
        intro h
        exact hvT ⟨e,h,rfl⟩
      have hpay : paysAt f e ∉ C := by
        intro hp
        exact hn (mem_owned.mpr ⟨he,hp⟩)
      have hname : f e = e.2 := by
        rcases hf e with h|h
        · rw [paysAt,if_pos h] at hpay
          exact (hpay hvC).elim
        · exact h
      refine ⟨e,?_,hname⟩
      refine mem_entries.mpr ⟨List.mem_toFinset.mp he,?_,?_⟩
      · have hout : e.1 ∉ C := by
          intro hin
          apply hpay
          unfold paysAt
          split <;> assumption
        simpa using hout
      · simpa using hvC
    · subst v
      obtain ⟨heA,hpay⟩ := mem_owned.mp he
      have hvn : e.1 ∉ C := by simpa using hvT
      have hname : f e = e.1 := by
        rcases hf e with h|h
        · exact h
        · by_cases h₁ : f e = e.1
          · exact h₁
          · rw [paysAt,if_neg h₁] at hpay
            exact (hvn hpay).elim
      refine ⟨e,mem_entries.mpr ⟨List.mem_toFinset.mp heA,by simpa,?_⟩,hname⟩
      unfold paysAt at hpay
      rw [if_pos hname] at hpay
      simpa using hpay
  · rintro ⟨e,he,rfl⟩
    obtain ⟨heA,ho,hi⟩ := mem_entries.mp he
    have heA' : e ∈ A := List.mem_toFinset.mpr heA
    have hout : e.1 ∉ C := by simpa using ho
    have hin : e.2 ∈ C := by simpa using hi
    rcases hf e with h|h
    · right
      refine ⟨⟨e,mem_owned.mpr ⟨heA',?_⟩,h.symm⟩,?_⟩
      · rw [paysAt,if_pos h]
        exact hin
      · simpa [h] using hout
    · left
      refine ⟨by simpa [h] using hin,?_⟩
      intro hv
      obtain ⟨q,hq,hqv⟩ := hv
      have hqe : q = e := arc_unique_target ht (mem_owned.mp hq).1 heA' (hqv.trans h)
      subst q
      have hp := (mem_owned.mp hq).2
      have hn : f e ≠ e.1 := by
        intro h₁
        have heq : e.1 = e.2 := h₁.symm.trans h
        exact hout (heq.symm ▸ hin)
      rw [paysAt,if_neg hn] at hp
      exact hout hp

private theorem image_entries_false (f : V × V → V)
    [Fintype V]
    (hf : ∀ e, f e = e.1 ∨ f e = e.2) (C : Finset V)
    {r : V} {l : List V} (ht : IsTour r l) :
    (ports C (owned f C (arcs r l r).toFinset)).2 =
      (entries (fun v => decide (v ∉ C)) r l).image f := by
  let A := (arcs r l r).toFinset
  ext v
  simp only [ports, sources, targets, mem_union, mem_sdiff, mem_image]
  constructor
  · rintro (⟨hvC,hvS⟩|⟨⟨e,he,hv⟩,hvS⟩)
    · have hvA : v ∈ sources A := by rw [arc_sources ht]; simp
      obtain ⟨e,he,hv⟩ := mem_image.mp hvA
      subst v
      have hn : e ∉ owned f C A := by
        intro h
        exact hvS ⟨e,h,rfl⟩
      have hpay : paysAt f e ∉ C := by
        intro hp
        exact hn (mem_owned.mpr ⟨he,hp⟩)
      have hname : f e = e.1 := by
        rcases hf e with h|h
        · exact h
        · by_cases h₁ : f e = e.1
          · exact h₁
          · rw [paysAt,if_neg h₁] at hpay
            exact (hpay hvC).elim
      refine ⟨e,?_,hname⟩
      refine mem_entries.mpr ⟨List.mem_toFinset.mp he,?_,?_⟩
      · simpa using hvC
      · have hout : e.2 ∉ C := by
          intro hin
          apply hpay
          unfold paysAt
          split <;> assumption
        simpa using hout
    · subst v
      obtain ⟨heA,hpay⟩ := mem_owned.mp he
      have hvn : e.2 ∉ C := by simpa using hvS
      have hname : f e = e.2 := by
        rcases hf e with h|h
        · rw [paysAt,if_pos h] at hpay
          exact (hvn hpay).elim
        · exact h
      refine ⟨e,mem_entries.mpr ⟨List.mem_toFinset.mp heA,?_,by simpa⟩,hname⟩
      have hn : f e ≠ e.1 := by
        intro h₁
        rw [paysAt,if_pos h₁] at hpay
        exact hvn hpay
      rw [paysAt,if_neg hn] at hpay
      simpa using hpay
  · rintro ⟨e,he,rfl⟩
    obtain ⟨heA,hi,ho⟩ := mem_entries.mp he
    have heA' : e ∈ A := List.mem_toFinset.mpr heA
    have hin : e.1 ∈ C := by simpa using hi
    have hout : e.2 ∉ C := by simpa using ho
    rcases hf e with h|h
    · left
      refine ⟨by simpa [h] using hin,?_⟩
      intro hv
      obtain ⟨q,hq,hqv⟩ := hv
      have hqe : q = e := arc_unique_source ht (mem_owned.mp hq).1 heA' (hqv.trans h)
      subst q
      have hp := (mem_owned.mp hq).2
      rw [paysAt,if_pos h] at hp
      exact hout hp
    · right
      refine ⟨⟨e,mem_owned.mpr ⟨heA',?_⟩,h.symm⟩,?_⟩
      · rw [paysAt]
        split
        · rename_i h₁
          have heq : e.1 = e.2 := h₁.symm.trans h
          exact heq ▸ hin
        · exact hin
      · simpa [h] using hout

/-- Ownership changes tour crossings into the two rows of port names. -/
theorem ports_owned (f : V × V → V) (hf : ∀ e, f e = e.1 ∨ f e = e.2)
    [Fintype V]
    (C : Finset V) {r : V} {l : List V} (ht : IsTour r l) :
    ports C (owned f C (arcs r l r).toFinset) =
      ((entries (fun v => decide (v ∈ C)) r l).image f,
        (entries (fun v => decide (v ∉ C)) r l).image f) := by
  exact Prod.ext (image_entries_true f hf C ht) (image_entries_false f hf C ht)

/-- A prefix cluster has the two endpoint rows from the hierarchy keys. -/
theorem ports_at_prefix (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V)
    [Fintype V]
    (z : V) (d : ℕ) {r : V} {l : List V} (ht : IsTour r l) :
    let C := univ.filter (fun x => block a H d x = block a H d z)
    ports C (owned (arcName a H D) C (arcs r l r).toFinset) =
      ((entries (side a H z true d) r l).image (arcName a H D),
        (entries (side a H z false d) r l).image (arcName a H D)) := by
  dsimp only
  rw [ports_owned _ (name_endpoint a H D) _ ht]
  congr 2
  · congr 1
    ext e
    simp [side]
  · congr 1
    ext e
    simp [side]

#print axioms sources_eq
#print axioms targets_eq
#print axioms owned_union
#print axioms owned_univ
#print axioms owned_disjoint
#print axioms owned_touches
#print axioms ports_owned
#print axioms ports_at_prefix

end TourDecomposition
