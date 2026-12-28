import ComponentBorders

/-!
# Growth of a shore with a small boundary

Start with a tree on m + 1 vertices in the shore. Include all its neighbors in the shore at each step.
Two edges to the same new vertex would close a short cycle. The same applies to an extra internal edge.
Each step increases the diameter bound by two. The internal degree or the cut size gives a lower bound on growth.
-/

namespace RailBridge.Uniform
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
private theorem joins_insert_edge {X : Finset E} {S : Finset V} {v p : V} {e : E}
    (hj : Joins g X S) (hp : p ∈ S) (hv : v ∉ S)
    (he₁ : (g e).1 = v ∧ (g e).2 = p ∨ (g e).1 = p ∧ (g e).2 = v) :
    Joins g (insert e X) (insert v S) := by
  intro a ha b hb f hf
  have he : e ∈ insert e X ∩ inside g (insert v S) := by
    refine mem_inter.mpr ⟨mem_insert_self _ _,mem_inside.mpr ?_⟩
    rcases he₁ with he₁|he₁ <;> simp [he₁,hp]
  have hep : f v = f p := by
    have h := hf e he
    rcases he₁ with he₁|he₁
    · simpa [he₁] using h
    · simpa [he₁] using h.symm
  have hflat : ∀ d ∈ X ∩ inside g S, f (g d).1 = f (g d).2 := by
    intro d hd
    exact hf d (mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hd).1,
      mem_inside.mpr ⟨mem_insert_of_mem (mem_inside.mp (mem_inter.mp hd).2).1,
        mem_insert_of_mem (mem_inside.mp (mem_inter.mp hd).2).2⟩⟩)
  have hconst (x : V) (hx : x ∈ insert v S) : f v = f x := by
    rcases mem_insert.mp hx with rfl|hx
    · rfl
    · exact hep.trans (hj p hp x hx f hflat)
  exact (hconst a ha).symm.trans (hconst b hb)

omit [Fintype V] in
theorem exists_seed_tree {A : Finset V} {X : Finset E} (hj : Joins g X A) {n : ℕ}
    (hp : 1 ≤ n) (hn : n ≤ A.card) :
    ∃ S ⊆ A, ∃ T ⊆ X ∩ inside g S,
      S.card = n ∧ T.card + 1 = S.card ∧ Joins g T S := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hz : n = 0
      · subst n
        obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
        refine ⟨{a},singleton_subset_iff.mpr ha,∅,empty_subset _,card_singleton a,by simp,?_⟩
        intro x hx y hy
        simp only [mem_singleton] at hx hy
        subst x
        subst y
        rfl
      · have hnpos : 1 ≤ n := by omega
        have hnle : n ≤ A.card := by omega
        obtain ⟨S,hSA,T,hTS,hScard,hTcard,hTj⟩ := ih hnpos hnle
        have hSne : S.Nonempty := card_pos.mp (by omega)
        have hSproper : S ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hSA,fun hEq => by
          rw [hEq] at hScard
          omega⟩
        have hcross := joins_iff_cut.mp hj S hSne hSproper
        obtain ⟨e,heX,heAcross⟩ := not_disjoint_iff.mp hcross
        obtain ⟨he1A,he2A,hsep⟩ := mem_across.mp heAcross
        have heT : e ∉ T := fun heT => hsep ⟨
          fun _ => (mem_inside.mp (mem_inter.mp (hTS heT)).2).2,
          fun _ => (mem_inside.mp (mem_inter.mp (hTS heT)).2).1⟩
        by_cases he1S : (g e).1 ∈ S
        · have he2S : (g e).2 ∉ S := fun he2S => hsep ⟨fun _ => he2S,fun _ => he1S⟩
          refine ⟨insert (g e).2 S,insert_subset he2A hSA,insert e T,?_,?_,?_,?_⟩
          · intro d hd
            rcases mem_insert.mp hd with rfl|hd
            · exact mem_inter.mpr ⟨heX,mem_inside.mpr ⟨mem_insert_of_mem he1S,mem_insert_self _ _⟩⟩
            · obtain ⟨hdx,hdS⟩ := mem_inter.mp (hTS hd)
              obtain ⟨hd1,hd2⟩ := mem_inside.mp hdS
              exact mem_inter.mpr ⟨hdx,mem_inside.mpr ⟨mem_insert_of_mem hd1,mem_insert_of_mem hd2⟩⟩
          · rw [card_insert_of_not_mem he2S,hScard]
          · rw [card_insert_of_not_mem heT,hTcard,card_insert_of_not_mem he2S]
          · exact joins_insert_edge hTj he1S he2S (.inr ⟨rfl,rfl⟩)
        · have he2S : (g e).2 ∈ S := of_not_not fun hne2 =>
            hsep ⟨fun h => (he1S h).elim,fun h => (hne2 h).elim⟩
          refine ⟨insert (g e).1 S,insert_subset he1A hSA,insert e T,?_,?_,?_,?_⟩
          · intro d hd
            rcases mem_insert.mp hd with rfl|hd
            · exact mem_inter.mpr ⟨heX,mem_inside.mpr ⟨mem_insert_self _ _,mem_insert_of_mem he2S⟩⟩
            · obtain ⟨hdx,hdS⟩ := mem_inter.mp (hTS hd)
              obtain ⟨hd1,hd2⟩ := mem_inside.mp hdS
              exact mem_inter.mpr ⟨hdx,mem_inside.mpr ⟨mem_insert_of_mem hd1,mem_insert_of_mem hd2⟩⟩
          · rw [card_insert_of_not_mem he1S,hScard]
          · rw [card_insert_of_not_mem heT,hTcard,card_insert_of_not_mem he1S]
          · exact joins_insert_edge hTj he2S he1S (.inl ⟨rfl,rfl⟩)

omit [Fintype V] in
theorem selected_connected_edges {X : Finset E} {A : Finset V}
    (ha : A.Nonempty) (hj : Joins g X A) :
    A.card ≤ (X ∩ inside g A).card + 1 := by
  obtain ⟨S,hSA,T,hTS,hScard,hTcard,_⟩ :=
    exists_seed_tree hj (n := A.card) (card_pos.mpr ha) (le_refl _)
  have hSAeq : S = A := eq_of_subset_of_card_le hSA (by omega)
  subst S
  have hle := card_le_card hTS
  omega

/-- Each pair of vertices lies in a connected set of at most d vertices. -/
private def ShortTree (g : E → V × V) (T : Finset E) (U : Finset V) (d : ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∃ W ⊆ U,
    x ∈ W ∧ y ∈ W ∧ Joins g T W ∧ W.card ≤ d

omit [Fintype V] in
private theorem inside_eq_tree {A U : Finset V} {T : Finset E} {d k : ℕ}
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : ∀ W : Finset V, W ⊆ A → 2 ≤ W.card → W.card < k →
      (inside g W).card < W.card)
    (hUA : U ⊆ A) (hTU : T ⊆ inside g U) (hd : d < k)
    (hs : ShortTree g T U d) : inside g U = T := by
  apply Subset.antisymm
  · intro e heU
    by_contra heT
    obtain ⟨W,hWU,h1W,h2W,hWj,hWcard⟩ :=
      hs (g e).1 (mem_inside.mp heU).1 (g e).2 (mem_inside.mp heU).2
    have hWne : W.Nonempty := ⟨_,h1W⟩
    have hWtwo : 2 ≤ W.card := one_lt_card.mpr ⟨_,h1W,_,h2W,hl e⟩
    have htree := selected_connected_edges hWne hWj
    have heInsideW : e ∈ inside g W := mem_inside.mpr ⟨h1W,h2W⟩
    have heNot : e ∉ T ∩ inside g W := fun h => heT (mem_inter.mp h).1
    have hsub : insert e (T ∩ inside g W) ⊆ inside g W := by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact heInsideW
      · exact (mem_inter.mp ha).2
    have hlarge : W.card ≤ (inside g W).card := by
      have hc := card_le_card hsub
      rw [card_insert_of_not_mem heNot] at hc
      omega
    have hsmall := hg W (hWU.trans hUA) hWtwo (lt_of_le_of_lt hWcard hd)
    omega
  · exact hTU

private def innerEnd (U : Finset V) (e : E) : V :=
  if (g e).1 ∈ U then (g e).1 else (g e).2

private def outerEnd (U : Finset V) (e : E) : V :=
  if (g e).1 ∈ U then (g e).2 else (g e).1

omit [Fintype V] [DecidableEq E] in
private theorem ends_of_border {U : Finset V} {e : E} (he : e ∈ border g U) :
    innerEnd (g := g) U e ∈ U ∧ outerEnd (g := g) U e ∉ U ∧
      ((g e).1 = innerEnd (g := g) U e ∧ (g e).2 = outerEnd (g := g) U e ∨
       (g e).1 = outerEnd (g := g) U e ∧ (g e).2 = innerEnd (g := g) U e) := by
  have hsep := mem_border.mp he
  by_cases h1 : (g e).1 ∈ U
  · have h2 : (g e).2 ∉ U := fun h2 => hsep ⟨fun _ => h2,fun _ => h1⟩
    simp [innerEnd,outerEnd,h1,h2]
  · have h2 : (g e).2 ∈ U := of_not_not fun hn2 =>
      hsep ⟨fun h => (h1 h).elim,fun h => (hn2 h).elim⟩
    simp [innerEnd,outerEnd,h1,h2]

omit [Fintype V] [DecidableEq E] in
private theorem outer_in_of_inside {A U : Finset V} {e : E}
    (heA : e ∈ inside g A) : outerEnd (g := g) U e ∈ A := by
  by_cases h : (g e).1 ∈ U <;> simp [outerEnd,h,(mem_inside.mp heA).1,(mem_inside.mp heA).2]

omit [Fintype V] in
private theorem crossing_injective {A U : Finset V} {T : Finset E} {d k : ℕ}
    (hg : ∀ W : Finset V, W ⊆ A → 2 ≤ W.card → W.card < k →
      (inside g W).card < W.card)
    (hUA : U ⊆ A) (hTU : T ⊆ inside g U) (hs : ShortTree g T U d)
    (hd : d + 1 < k) : Set.InjOn (outerEnd (g := g) U) (inside g A ∩ border g U) := by
  intro e he f hf hout
  by_contra hef
  have heEnds := ends_of_border (g := g) (U := U) (e := e) he.2
  have hfEnds := ends_of_border (g := g) (U := U) (e := f) hf.2
  let x := innerEnd (g := g) U e
  let y := innerEnd (g := g) U f
  let z := outerEnd (g := g) U e
  obtain ⟨W,hWU,hxW,hyW,hWj,hWcard⟩ := hs x heEnds.1 y hfEnds.1
  have hzU : z ∉ U := heEnds.2.1
  have hzW : z ∉ W := fun hz => hzU (hWU hz)
  have hWne : W.Nonempty := ⟨x,hxW⟩
  have htree := selected_connected_edges hWne hWj
  let Q := insert e (insert f (T ∩ inside g W))
  have heT : e ∉ T := fun heT => (mem_border.mp he.2) ⟨
    fun _ => (mem_inside.mp (hTU heT)).2,
    fun _ => (mem_inside.mp (hTU heT)).1⟩
  have hfT : f ∉ T := fun hfT => (mem_border.mp hf.2) ⟨
    fun _ => (mem_inside.mp (hTU hfT)).2,
    fun _ => (mem_inside.mp (hTU hfT)).1⟩
  have heCore : e ∉ T ∩ inside g W := fun h => heT (mem_inter.mp h).1
  have hfCore : f ∉ T ∩ inside g W := fun h => hfT (mem_inter.mp h).1
  have hQcard : Q.card = (T ∩ inside g W).card + 2 := by
    rw [card_insert_of_not_mem (by simp [hef,heCore,hfCore]),
      card_insert_of_not_mem hfCore]
  have hQsub : Q ⊆ inside g (insert z W) := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · rcases heEnds.2.2 with h|h
      · exact mem_inside.mpr ⟨h.1 ▸ mem_insert_of_mem hxW,h.2 ▸ mem_insert_self _ _⟩
      · exact mem_inside.mpr ⟨h.1 ▸ mem_insert_self _ _,h.2 ▸ mem_insert_of_mem hxW⟩
    have hzF : outerEnd (g := g) U f = z := hout.symm
    rcases mem_insert.mp ha with rfl|ha
    ·
      rcases hfEnds.2.2 with h|h
      · exact mem_inside.mpr ⟨h.1 ▸ mem_insert_of_mem hyW,
          h.2 ▸ hzF ▸ mem_insert_self _ _⟩
      · exact mem_inside.mpr ⟨h.1 ▸ hzF ▸ mem_insert_self _ _,
          h.2 ▸ mem_insert_of_mem hyW⟩
    · obtain ⟨haT,haW⟩ := mem_inter.mp ha
      obtain ⟨ha1,ha2⟩ := mem_inside.mp haW
      exact mem_inside.mpr ⟨mem_insert_of_mem ha1,mem_insert_of_mem ha2⟩
  have hlarge : (insert z W).card ≤ (inside g (insert z W)).card := by
    have hQle := card_le_card hQsub
    rw [hQcard] at hQle
    rw [card_insert_of_not_mem hzW]
    omega
  have hZA : insert z W ⊆ A := insert_subset
    (outer_in_of_inside he.1) (hWU.trans hUA)
  have hZtwo : 2 ≤ (insert z W).card := by
    rw [card_insert_of_not_mem hzW]
    exact Nat.succ_le_succ (card_pos.mpr hWne)
  have hZsmall : (insert z W).card < k := by
    rw [card_insert_of_not_mem hzW]
    omega
  have hsmall := hg (insert z W) hZA hZtwo hZsmall
  omega

omit [Fintype V] [DecidableEq E] in
private theorem degree_volume_lower
    (h4 : ∀ v, (border g {v}).card = 4) (U : Finset V) :
    4 * U.card ≤ (border g U).card + 2 * (inside g U).card := by
  let P : Finpartition U := ⊥
  have hsum := border_sum (g := g) U P
  have hparts : ∑ B ∈ P.parts, (border g B).card =
      ∑ v ∈ U, (border g {v}).card := by
    simp [P,Finpartition.parts_bot]
  rw [hparts] at hsum
  simp_rw [h4] at hsum
  have hfilter : ((inside g U).filter fun e =>
      P.part (g e).1 ≠ P.part (g e).2).card ≤ (inside g U).card := card_filter_le _ _
  simp only [sum_const,smul_eq_mul] at hsum
  omega

omit [Fintype V] in
private theorem border_inside_lower {A U : Finset V} {c : ℕ}
    (hUA : U ⊆ A) (hd : (border g A).card ≤ c) :
    (border g U).card ≤ (inside g A ∩ border g U).card + c := by
  have hsub : border g U ⊆ (inside g A ∩ border g U) ∪ border g A := by
    intro e he
    by_cases heA : e ∈ inside g A
    · exact mem_union_left _ (mem_inter.mpr ⟨heA,he⟩)
    · apply mem_union_right
      apply mem_border.mpr
      have hsep := mem_border.mp he
      by_cases h1 : (g e).1 ∈ U
      · have h2 : (g e).2 ∉ U := fun h2 => hsep ⟨fun _ => h2,fun _ => h1⟩
        have h1A : (g e).1 ∈ A := hUA h1
        have h2A : (g e).2 ∉ A := fun h2A => heA (mem_inside.mpr ⟨h1A,h2A⟩)
        simp [h1A,h2A]
      · have h2 : (g e).2 ∈ U := of_not_not fun hn2 =>
          hsep ⟨fun h => (h1 h).elim,fun h => (hn2 h).elim⟩
        have h2A : (g e).2 ∈ A := hUA h2
        have h1A : (g e).1 ∉ A := fun h1A => heA (mem_inside.mpr ⟨h1A,h2A⟩)
        simp [h1A,h2A]
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  omega

omit [Fintype V] in
private theorem shortTree_expand {A U : Finset V} {T : Finset E} {d : ℕ}
    (hs : ShortTree g T U d) :
    ShortTree g (T ∪ (inside g A ∩ border g U))
      (U ∪ (inside g A ∩ border g U).image (outerEnd (g := g) U)) (d + 2) := by
  let B := inside g A ∩ border g U
  let N := B.image (outerEnd (g := g) U)
  have attach {x : V} (hx : x ∈ N) :
      ∃ e ∈ B, outerEnd (g := g) U e = x := by
    exact mem_image.mp hx
  intro x hx y hy
  rcases mem_union.mp hx with hxU|hxN <;> rcases mem_union.mp hy with hyU|hyN
  · obtain ⟨W,hWU,hxW,hyW,hWj,hWcard⟩ := hs x hxU y hyU
    exact ⟨W,hWU.trans subset_union_left,hxW,hyW,
      joins_mono hWj subset_union_left,by omega⟩
  · obtain ⟨e,heB,heOut⟩ := attach hyN
    have heB' : e ∈ inside g A ∩ border g U := by simpa [B] using heB
    have heEnds := ends_of_border (g := g) (U := U) (e := e) (mem_inter.mp heB').2
    let p := innerEnd (g := g) U e
    obtain ⟨W,hWU,hxW,hpW,hWj,hWcard⟩ := hs x hxU p heEnds.1
    have hyU' : y ∉ U := heOut ▸ heEnds.2.1
    have hyW : y ∉ W := fun h => hyU' (hWU h)
    refine ⟨insert y W,?_,mem_insert_of_mem hxW,mem_insert_self _ _,?_,?_⟩
    · exact insert_subset (mem_union_right _ hyN) (hWU.trans subset_union_left)
    · have horient : (g e).1 = y ∧ (g e).2 = p ∨
          (g e).1 = p ∧ (g e).2 = y := by
        rcases heEnds.2.2 with h|h <;> simp_all [p]
      exact joins_mono (joins_insert_edge hWj hpW hyW horient)
        (insert_subset (mem_union_right _ heB') subset_union_left)
    · rw [card_insert_of_not_mem hyW]
      omega
  · obtain ⟨e,heB,heOut⟩ := attach hxN
    have heB' : e ∈ inside g A ∩ border g U := by simpa [B] using heB
    have heEnds := ends_of_border (g := g) (U := U) (e := e) (mem_inter.mp heB').2
    let p := innerEnd (g := g) U e
    obtain ⟨W,hWU,hpW,hyW,hWj,hWcard⟩ := hs p heEnds.1 y hyU
    have hxU' : x ∉ U := heOut ▸ heEnds.2.1
    have hxW : x ∉ W := fun h => hxU' (hWU h)
    refine ⟨insert x W,?_,mem_insert_self _ _,mem_insert_of_mem hyW,?_,?_⟩
    · exact insert_subset (mem_union_right _ hxN) (hWU.trans subset_union_left)
    · have horient : (g e).1 = x ∧ (g e).2 = p ∨
          (g e).1 = p ∧ (g e).2 = x := by
        rcases heEnds.2.2 with h|h <;> simp_all [p]
      exact joins_mono (joins_insert_edge hWj hpW hxW horient)
        (insert_subset (mem_union_right _ heB') subset_union_left)
    · rw [card_insert_of_not_mem hxW]
      omega
  · obtain ⟨e,heB,heOut⟩ := attach hxN
    obtain ⟨f,hfB,hfOut⟩ := attach hyN
    have heB' : e ∈ inside g A ∩ border g U := by simpa [B] using heB
    have hfB' : f ∈ inside g A ∩ border g U := by simpa [B] using hfB
    have heEnds := ends_of_border (g := g) (U := U) (e := e) (mem_inter.mp heB').2
    have hfEnds := ends_of_border (g := g) (U := U) (e := f) (mem_inter.mp hfB').2
    let p := innerEnd (g := g) U e
    let q := innerEnd (g := g) U f
    obtain ⟨W,hWU,hpW,hqW,hWj,hWcard⟩ := hs p heEnds.1 q hfEnds.1
    have hxU' : x ∉ U := heOut ▸ heEnds.2.1
    have hyU' : y ∉ U := hfOut ▸ hfEnds.2.1
    have hxW : x ∉ W := fun h => hxU' (hWU h)
    have hyW : y ∉ W := fun h => hyU' (hWU h)
    by_cases hxy : x = y
    · refine ⟨insert x W,?_,mem_insert_self _ _,by simp [← hxy],?_,?_⟩
      · exact insert_subset (mem_union_right _ hxN) (hWU.trans subset_union_left)
      · have horient : (g e).1 = x ∧ (g e).2 = p ∨
            (g e).1 = p ∧ (g e).2 = x := by
          rcases heEnds.2.2 with h|h <;> simp_all [p]
        exact joins_mono (joins_insert_edge hWj hpW hxW horient)
          (insert_subset (mem_union_right _ heB') subset_union_left)
      · rw [card_insert_of_not_mem hxW]
        omega
    · have hyInsert : y ∉ insert x W := by simp [Ne.symm hxy,hyW]
      have heOrient : (g e).1 = x ∧ (g e).2 = p ∨
          (g e).1 = p ∧ (g e).2 = x := by
        rcases heEnds.2.2 with h|h <;> simp_all [p]
      have hfirst : Joins g (insert e T) (insert x W) :=
        joins_insert_edge hWj hpW hxW heOrient
      have hqInsert : q ∈ insert x W := mem_insert_of_mem hqW
      refine ⟨insert y (insert x W),?_,mem_insert_of_mem (mem_insert_self _ _),
        mem_insert_self _ _,?_,?_⟩
      · exact insert_subset (mem_union_right _ hyN)
          (insert_subset (mem_union_right _ hxN) (hWU.trans subset_union_left))
      · have hfOrient : (g f).1 = y ∧ (g f).2 = q ∨
            (g f).1 = q ∧ (g f).2 = y := by
          rcases hfEnds.2.2 with h|h <;> simp_all [q]
        exact joins_mono (joins_insert_edge hfirst hqInsert hyInsert hfOrient)
          (insert_subset (mem_union_right _ hfB')
            (insert_subset (mem_union_right _ heB') subset_union_left))
      · rw [card_insert_of_not_mem hyInsert,card_insert_of_not_mem hxW]
        omega

private structure GrowthState (g : E → V × V) (A : Finset V) (m : ℕ) (F : ℕ → ℕ) (i : ℕ) where
  U : Finset V
  T : Finset E
  vertices : U ⊆ A
  edges : T ⊆ inside g U
  tree : T.card + 1 = U.card
  short : ShortTree g T U (m + 1 + 2 * i)
  large : F i ≤ U.card

omit [Fintype V] in
private def grow_state {A : Finset V} {m i k : ℕ} {F : ℕ → ℕ}
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : ∀ U : Finset V, U ⊆ A → 2 ≤ U.card → U.card < k →
      (inside g U).card < U.card)
    (hs : ∀ U ⊆ A, (inside g U).card + 1 = U.card → F i ≤ U.card →
      F (i+1) ≤ U.card + (inside g A ∩ border g U).card)
    (hik : m + 2 + 2 * i < k)
    (s : GrowthState g A m F i) : GrowthState g A m F (i + 1) := by
  let B := inside g A ∩ border g s.U
  let N := B.image (outerEnd (g := g) s.U)
  let U' := s.U ∪ N
  let T' := s.T ∪ B
  have hinside : inside g s.U = s.T := inside_eq_tree hl hg s.vertices s.edges
    (by omega : m + 1 + 2 * i < k) s.short
  have hinj : Set.InjOn (outerEnd (g := g) s.U) B := by
    simpa [B] using crossing_injective hg s.vertices s.edges s.short
      (by omega : m + 1 + 2 * i + 1 < k)
  have hNcard : N.card = B.card := card_image_of_injOn hinj
  have hUN : Disjoint s.U N := by
    refine disjoint_left.mpr ?_
    intro x hxU hxN
    obtain ⟨e,heB,rfl⟩ := mem_image.mp hxN
    exact (ends_of_border (g := g) (U := s.U) (e := e)
      (mem_inter.mp heB).2).2.1 hxU
  have hTB : Disjoint s.T B := by
    refine disjoint_left.mpr ?_
    intro e heT heB
    exact (mem_border.mp (mem_inter.mp heB).2) <| iff_of_true
      (mem_inside.mp (s.edges heT)).1 (mem_inside.mp (s.edges heT)).2
  have hUcard : U'.card = s.U.card + B.card := by
    simp only [U',card_union_of_disjoint hUN,hNcard]
  have hTcard : T'.card = s.T.card + B.card := by
    simp only [T',card_union_of_disjoint hTB]
  have hvertices : U' ⊆ A := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact s.vertices hx
    · obtain ⟨e,heB,rfl⟩ := mem_image.mp hx
      exact outer_in_of_inside (mem_inter.mp heB).1
  have hedges : T' ⊆ inside g U' := by
    intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨h1,h2⟩ := mem_inside.mp (s.edges he)
      exact mem_inside.mpr ⟨mem_union_left _ h1,mem_union_left _ h2⟩
    · have hends := ends_of_border (g := g) (U := s.U) (e := e) (mem_inter.mp he).2
      have hi : innerEnd (g := g) s.U e ∈ U' := mem_union_left _ hends.1
      have ho : outerEnd (g := g) s.U e ∈ U' := mem_union_right _
        (mem_image.mpr ⟨e,he,rfl⟩)
      rcases hends.2.2 with h|h
      · exact mem_inside.mpr ⟨h.1 ▸ hi,h.2 ▸ ho⟩
      · exact mem_inside.mpr ⟨h.1 ▸ ho,h.2 ▸ hi⟩
  have hlarge : F (i+1) ≤ U'.card := by
    rw [hUcard]
    exact hs _ s.vertices (by rw [hinside]; exact s.tree) s.large
  exact {
    U := U'
    T := T'
    vertices := hvertices
    edges := hedges
    tree := by rw [hTcard,hUcard]; have := s.tree; omega
    short := by simpa [U',T',Nat.mul_add] using shortTree_expand (A := A) s.short
    large := hlarge
  }

omit [Fintype V] in
private theorem grow_from {A : Finset V} {m r k : ℕ} {F : ℕ → ℕ}
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : ∀ U : Finset V, U ⊆ A → 2 ≤ U.card → U.card < k →
      (inside g U).card < U.card)
    (hr : m + 2 * r < k) (s0 : GrowthState g A m F 0)
    (hs : ∀ i, ∀ U ⊆ A, (inside g U).card + 1 = U.card → F i ≤ U.card →
      F (i+1) ≤ U.card + (inside g A ∩ border g U).card) :
    F r ≤ A.card := by
  have states : ∀ i, i ≤ r → GrowthState g A m F i := by
    intro i hi
    induction i with
    | zero => exact s0
    | succ i ih =>
        exact grow_state hl hg (hs i) (by omega) (ih (by omega))
  let s := states r (le_refl r)
  exact s.large.trans (card_le_card s.vertices)

omit [Fintype V] in
/-- Count the vertices within distance r of one vertex in a shore
with minimum internal degree d+1. The shore can have several components. -/
theorem internal_growth {A : Finset V} {d r k : ℕ}
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : ∀ U : Finset V, U ⊆ A → 2 ≤ U.card → U.card < k →
      (inside g U).card < U.card)
    (ha : A.Nonempty) (hr : 2 * r < k)
    (hd : ∀ U ⊆ A, (d+1) * U.card ≤
      2 * (inside g U).card + (inside g A ∩ border g U).card) :
    d ^ r + 2 * (∑ j ∈ range r, d ^ j) ≤ A.card := by
  obtain ⟨v,hv⟩ := ha
  let F (i : ℕ) := d ^ i + 2 * (∑ j ∈ range i, d ^ j)
  let s : GrowthState g A 0 F 0 := {
    U := {v}
    T := ∅
    vertices := singleton_subset_iff.mpr hv
    edges := empty_subset _
    tree := by simp
    short := by
      intro x hx y hy
      refine ⟨{v},Subset.rfl,hx,hy,?_,by simp⟩
      intro a ha b hb
      rw [mem_singleton.mp ha,mem_singleton.mp hb]
    large := by simp [F]
  }
  apply grow_from hl hg (by omega : 0 + 2 * r < k) s
  intro i U hu ht hf
  have h := hd U hu
  rw [add_mul,one_mul] at h
  have hs : F (i+1) = d * F i + 2 := by
    simp only [F,pow_succ',sum_range_succ',pow_zero,← mul_sum]
    ring
  rw [hs]
  have := Nat.mul_le_mul_left d hf
  omega

#print axioms internal_growth

omit [Fintype V] in
/-- The absence of short cycles inside the shore forces exponential growth. -/
theorem large_shore {A : Finset V} {r k m : ℕ}
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h4 : ∀ v, (border g {v}).card = 4)
    (hg : ∀ U : Finset V, U ⊆ A → 2 ≤ U.card → U.card < k →
      (inside g U).card < U.card)
    (hr : m + 2 + 2 * r ≤ k) (hj : Joins g univ A)
    (ha : m + 1 ≤ A.card) (hd : (border g A).card ≤ 2 * m + 1) :
    m + 3 ^ r ≤ A.card := by
  obtain ⟨S,hSA,T,hTS,hScard,hTcard,hTj⟩ :=
    exists_seed_tree hj (n := m + 1) (by omega) ha
  rw [univ_inter] at hTS
  have hshort : ShortTree g T S (m + 1) := by
    intro x hx y hy
    exact ⟨S,Subset.rfl,hx,hy,hTj,by omega⟩
  let s0 : GrowthState g A m (fun i => m + 3 ^ i) 0 := {
    U := S
    T := T
    vertices := hSA
    edges := hTS
    tree := hTcard
    short := by simpa using hshort
    large := by simp [hScard]
  }
  apply grow_from hl hg (by omega : m + 2 * r < k) s0
  intro i U hu ht hf
  have hvolume := degree_volume_lower h4 U
  have hborder := border_inside_lower hu hd
  rw [pow_succ]
  omega

#print axioms large_shore

end
end RailBridge.Uniform
