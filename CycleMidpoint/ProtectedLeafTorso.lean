import CycleMidpoint.Separator

namespace CycleMidpoint

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The graph induced by `T`, with the boundary `S` filled to a clique. -/
def leafTorso (g : V → V → Prop) (T S : Finset V) :
    {v : V // v ∈ T} → {v : V // v ∈ T} → Prop :=
  fun u v ↦ g u v ∨ (u.1 ∈ S ∧ v.1 ∈ S ∧ u ≠ v)

lemma leafTorso_symmetric (hsymm : Symmetric g) :
    Symmetric (leafTorso g T S) := by
  rintro u v (huv | ⟨hu, hv, hne⟩)
  · exact Or.inl (hsymm huv)
  · exact Or.inr ⟨hv, hu, hne.symm⟩

lemma leafTorso_irreflexive (hirr : Irreflexive g) :
    Irreflexive (leafTorso g T S) := by
  intro u h
  rcases h with h | ⟨-, -, hne⟩
  · exact hirr u h
  · exact hne rfl

/-- Each added boundary edge has a path with no internal vertex in `T`. -/
def ExternalClique (g : V → V → Prop) (T S : Finset V) : Prop :=
  ∀ f : V → Bool,
    (∀ u v, g u v → (u ∉ T ∨ v ∉ T) → f u = f v) →
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y → g x y ∨ f x = f y

private def LeafCandidate
    (g : V → V → Prop) (P T S : Finset V) : Prop :=
  S ⊆ T ∧
  S.card ≤ 2 ∧
  (T \ S).Nonempty ∧
  (∀ ⦃v⦄, v ∈ P → v ∈ T → v ∈ S) ∧
  (∀ ⦃v⦄, v ∈ T → v ∉ S → ∀ ⦃w⦄, g v w → w ∈ T) ∧
  ConnectedAway (leafTorso g T S) ∅ ∧
  ExternalClique g T S

private lemma initial_candidate
    (hconnected : ConnectedAway g ∅)
    (P : Finset V) (hPcard : P.card ≤ 2) (hPclique : Clique g P)
    (hunprotected : ∃ v, v ∉ P) :
    LeafCandidate g P Finset.univ P := by
  refine ⟨Finset.subset_univ P, hPcard, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hunprotected
    exact ⟨v, by simp [hv]⟩
  · simp
  · simp
  · intro f hedge u _ v _
    let f' : V → Bool := fun a ↦ f ⟨a, Finset.mem_univ a⟩
    have heq := hconnected f' (by
      intro a _ b _ hab
      exact hedge ⟨a, Finset.mem_univ a⟩ (by simp)
        ⟨b, Finset.mem_univ b⟩ (by simp) (Or.inl hab))
      u.1 (by simp) v.1 (by simp)
    exact heq
  · intro _ _ x hx y hy hxy
    exact Or.inl (hPclique hx hy hxy)

private lemma reachable_eq_of_edge_constant
    {W : Type} {h : W → W → Prop}
    (hsymm : Symmetric h) (hirr : Irreflexive h)
    {D : Finset W} {a b : {w : W // w ∉ D}}
    (hr : (awayGraph h hsymm hirr D).Reachable a b)
    {q : W → Bool}
    (hq : ∀ u ∉ D, ∀ v ∉ D, h u v → q u = q v) :
    q a = q b := by
  let G := awayGraph h hsymm hirr D
  have walk_const : ∀ {u v : {w : W // w ∉ D}}
      (p : G.Walk u v), q u = q v := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons a b c hab p ih =>
        exact (hq a a.property b b.property hab).trans ih
  exact hr.elim walk_const

private lemma choose_color_away_from_clique
    {W : Type} [Fintype W] [DecidableEq W]
    {h : W → W → Prop} {D A : Finset W} {f : W → Bool}
    (hclique : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → x ≠ y → h x y)
    (hedge : ∀ x ∉ D, ∀ y ∉ D, h x y → f x = f y)
    {u v : W} (hu : u ∉ D) (hv : v ∉ D) (huv : f u ≠ f v) :
    ∃ b : Bool,
      (∃ w ∉ D, f w = b) ∧
      (∃ w ∉ D, f w ≠ b) ∧
      ∀ w ∈ A, w ∉ D → f w ≠ b := by
  classical
  by_cases hA : ∃ w ∈ A, w ∉ D
  · obtain ⟨s, hsA, hsD⟩ := hA
    refine ⟨!(f s), ?_, ?_, ?_⟩
    · by_cases hut : f u = !(f s)
      · exact ⟨u, hu, hut⟩
      · refine ⟨v, hv, ?_⟩
        cases hfu : f u <;> cases hfv : f v <;> cases hfs : f s <;> simp_all
    · exact ⟨s, hsD, by cases f s <;> simp⟩
    · intro w hwA hwD
      have hws : f w = f s := by
        by_cases h : w = s
        · exact congr_arg f h
        · exact hedge w hwD s hsD (hclique hwA hsA h)
      rw [hws]
      cases f s <;> simp
  · refine ⟨f u, ⟨u, hu, rfl⟩, ⟨v, hv, huv.symm⟩, ?_⟩
    intro w hwA hwD
    exact (hA ⟨w, hwA, hwD⟩).elim

omit [Fintype V] in
private lemma shrink_candidate
    {g : V → V → Prop} (hsymm : Symmetric g) (hirr : Irreflexive g)
    {P T S : Finset V}
    (hcandidate : LeafCandidate g P T S)
    (hnot : ¬ThreeConnected (leafTorso g T S)) :
    ∃ T' S', LeafCandidate g P T' S' ∧ T'.card < T.card := by
  classical
  let W := {v : V // v ∈ T}
  let h : W → W → Prop := leafTorso g T S
  have hhsymm : Symmetric h := leafTorso_symmetric hsymm
  have hhirr : Irreflexive h := leafTorso_irreflexive hirr
  obtain ⟨D, hDcard, hDfail, hDminimal⟩ := exists_minimal_separator hnot
  obtain ⟨f, hedge, u, hu, v, hv, huv⟩ := not_connectedAway_iff.mp hDfail
  let A : Finset W := Finset.univ.filter fun w ↦ w.1 ∈ S
  have hAclique : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → x ≠ y → h x y := by
    intro x hx y hy hxy
    exact Or.inr ⟨by simpa [A] using hx, by simpa [A] using hy, hxy⟩
  obtain ⟨b, hb, hbother, hbavoid⟩ :=
    choose_color_away_from_clique hAclique hedge hu hv huv
  let K : Finset W := Finset.univ.filter fun w ↦ w ∉ D ∧ f w = b
  let S' : Finset V := D.image Subtype.val
  let T' : Finset V := (D ∪ K).image Subtype.val
  have hS'T' : S' ⊆ T' := by
    intro x hx
    obtain ⟨w, hwD, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨w, Finset.mem_union_left K hwD, rfl⟩
  have hS'card : S'.card ≤ 2 := by
    rw [show S' = D.image Subtype.val by rfl,
      Finset.card_image_of_injective D Subtype.val_injective]
    exact hDcard
  have hKmem {w : W} (hwD : w ∉ D) (hwb : f w = b) : w ∈ K := by
    simp [K, hwD, hwb]
  have hT'mem {w : W} (hw : w ∈ D ∨ w ∈ K) : w.1 ∈ T' := by
    exact Finset.mem_image.mpr ⟨w, Finset.mem_union.mpr hw, rfl⟩
  have hS'mem {w : W} (hw : w ∈ D) : w.1 ∈ S' := by
    exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
  have hT'subset : T' ⊆ T := by
    intro x hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    exact w.property
  have houtT' : ∀ w : W, w ∉ D → f w ≠ b → w.1 ∉ T' := by
    intro w hwD hwb hwT
    obtain ⟨a, ha, haw⟩ := Finset.mem_image.mp hwT
    have haw' : a = w := Subtype.val_injective haw
    subst a
    rcases Finset.mem_union.mp ha with haD | haK
    · exact hwD haD
    · exact hwb (by
        have hspec : w ∉ D ∧ f w = b := by simpa [K] using haK
        exact hspec.2)
  have hnonempty : (T' \ S').Nonempty := by
    obtain ⟨w, hwD, hwb⟩ := hb
    have hwK := hKmem hwD hwb
    refine ⟨w.1, Finset.mem_sdiff.mpr ⟨hT'mem (Or.inr hwK), ?_⟩⟩
    intro hwS
    obtain ⟨z, hzD, hz⟩ := Finset.mem_image.mp hwS
    have hzw : z = w := Subtype.val_injective hz
    exact hwD (hzw ▸ hzD)
  have hPprotected : ∀ ⦃x⦄, x ∈ P → x ∈ T' → x ∈ S' := by
    intro x hxP hxT
    obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp hxT
    subst x
    rcases Finset.mem_union.mp hw with hwD | hwK
    · exact hS'mem hwD
    · have hspec : w ∉ D ∧ f w = b := by simpa [K] using hwK
      have hwD : w ∉ D := hspec.1
      have hwb : f w = b := hspec.2
      have hwS : w.1 ∈ S := hcandidate.2.2.2.1 hxP w.property
      exact (hbavoid w (by simp [A, hwS]) hwD hwb).elim
  have hretains :
      ∀ ⦃x⦄, x ∈ T' → x ∉ S' → ∀ ⦃y⦄, g x y → y ∈ T' := by
    intro x hxT hxS y hxy
    obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp hxT
    subst x
    have hwD : w ∉ D := by
      intro hwD
      exact hxS (hS'mem hwD)
    have hwK : w ∈ K := (Finset.mem_union.mp hw).resolve_left hwD
    have hwb : f w = b := (by simpa [K] using hwK : w ∉ D ∧ f w = b).2
    have hwOldS : w.1 ∉ S := by
      intro hwOldS
      exact hbavoid w (by simp [A, hwOldS]) hwD hwb
    have hyT : y ∈ T := hcandidate.2.2.2.2.1 w.property hwOldS hxy
    let z : W := ⟨y, hyT⟩
    by_cases hzD : z ∈ D
    · exact hT'mem (Or.inl hzD)
    · have hfz : f z = b := (hedge w hwD z hzD (Or.inl hxy)).symm.trans hwb
      exact hT'mem (Or.inr (hKmem hzD hfz))
  refine ⟨T', S', ⟨hS'T', hS'card, hnonempty, hPprotected, hretains, ?_, ?_⟩, ?_⟩
  · intro q hq x _ y _
    have hDnonempty : D.Nonempty := by
      by_cases hnon : D.Nonempty
      · exact hnon
      exfalso
      have hDempty : ¬D.Nonempty := hnon
      have hDeq : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hDempty
      subst D
      exact hDfail hcandidate.2.2.2.2.2.1
    obtain ⟨d, hdD⟩ := hDnonempty
    let put : (z : W) → z ∈ D ∨ z ∈ K → {x : V // x ∈ T'} :=
      fun z hz ↦ ⟨z.1, hT'mem hz⟩
    have hqOldEdge : ∀ (a : W) (haD : a ∉ D) (c : W) (hcD : c ∉ D), h a c →
        (if hab : f a = b then q (put a (Or.inr (hKmem haD hab))) else false) =
        (if hcb : f c = b then q (put c (Or.inr (hKmem hcD hcb))) else false) := by
      intro a haD c hcD hac
      have hfac : f a = f c := hedge a haD c hcD hac
      by_cases hab : f a = b
      · have hcb : f c = b := hfac.symm.trans hab
        simp only [dif_pos hab, dif_pos hcb]
        apply hq
        · simp
        · simp
        rcases hac with hac | ⟨haS, hcS, -⟩
        · exact Or.inl hac
        · exact (hbavoid a (by simp [A, haS]) haD hab).elim
      · have hcb : f c ≠ b := by
          intro hcb
          exact hab (hfac.trans hcb)
        simp [hab, hcb]
    have hqToD : ∀ (z : W) (hz : z ∈ D ∨ z ∈ K),
        q (put z hz) = q (put d (Or.inl hdD)) := by
      intro z hz
      rcases hz with hzD | hzK
      · by_cases hzd : z = d
        · subst z
          rfl
        · apply hq
          · simp
          · simp
          · refine Or.inr ⟨hS'mem hzD, hS'mem hdD, ?_⟩
            intro heq
            apply hzd
            apply Subtype.val_injective
            exact congrArg (fun x : {x : V // x ∈ T'} ↦ x.1) heq
      · have hzspec : z ∉ D ∧ f z = b := by simpa [K] using hzK
        obtain ⟨w, hwD, hdw, hr⟩ :=
          separator_vertex_attaches hhsymm hhirr hdD hzspec.1 (hDminimal d hdD)
        have hfw : f w = b :=
          (reachable_eq_of_edge_constant hhsymm hhirr hr hedge).symm.trans hzspec.2
        have hwK := hKmem hwD hfw
        have hreachEq : q (put z (Or.inr hzK)) = q (put w (Or.inr hwK)) := by
          let qOld : W → Bool := fun a ↦
            if haD : a ∉ D then
              if hab : f a = b then q (put a (Or.inr (hKmem haD hab))) else false
            else false
          have heq := reachable_eq_of_edge_constant hhsymm hhirr hr (q := qOld) (by
            intro a haD c hcD hac
            simpa [qOld, haD, hcD] using hqOldEdge a haD c hcD hac)
          simpa [qOld, hzspec.1, hzspec.2, hwD, hfw] using heq
        apply hreachEq.trans
        apply hq
        · simp
        · simp
        rcases hdw with hdw | ⟨hdS, hwS, -⟩
        · exact Or.inl (hsymm hdw)
        · exact (hbavoid w (by simp [A, hwS]) hwD hfw).elim
    have hx : q x = q (put d (Or.inl hdD)) := by
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp x.property
      have hzx' : put z (Finset.mem_union.mp hz) = x := Subtype.ext hzx
      rw [← hzx']
      exact hqToD z (Finset.mem_union.mp hz)
    have hy : q y = q (put d (Or.inl hdD)) := by
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp y.property
      have hzy' : put z (Finset.mem_union.mp hz) = y := Subtype.ext hzy
      rw [← hzy']
      exact hqToD z (Finset.mem_union.mp hz)
    exact hx.trans hy.symm
  · intro q hq x hxS y hyS hxy
    by_cases hgxy : g x y
    · exact Or.inl hgxy
    right
    obtain ⟨dx, hdxD, hdx⟩ := Finset.mem_image.mp hxS
    obtain ⟨dy, hdyD, hdy⟩ := Finset.mem_image.mp hyS
    obtain ⟨z, hzD, hzb⟩ := hbother
    have hqOld : ∀ a ∉ D, ∀ c ∉ D, h a c → f a ≠ b → q a.1 = q c.1 := by
      intro a haD c hcD hac hab
      have hcb : f c ≠ b := by
        intro hcb
        exact hab ((hedge a haD c hcD hac).trans hcb)
      have haT := houtT' a haD hab
      have hcT := houtT' c hcD hcb
      rcases hac with hac | ⟨haS, hcS, hacne⟩
      · exact hq a c hac (Or.inl haT)
      · rcases hcandidate.2.2.2.2.2.2 q (by
          intro p r hpr hout
          apply hq p r hpr
          rcases hout with hp | hr
          · exact Or.inl (fun hpT ↦ hp (hT'subset hpT))
          · exact Or.inr (fun hrT ↦ hr (hT'subset hrT)))
          haS hcS (by
            intro heq
            exact hacne (Subtype.val_injective heq)) with hgar | heq
        · exact hq a c hgar (Or.inl haT)
        · exact heq
    have htoZ : ∀ d : W, d ∈ D → q d.1 = q z.1 := by
      intro d hdD
      obtain ⟨w, hwD, hdw, hr⟩ :=
        separator_vertex_attaches hhsymm hhirr hdD hzD (hDminimal d hdD)
      have hfw_ne : f w ≠ b := by
        intro hfw
        exact hzb ((reachable_eq_of_edge_constant hhsymm hhirr hr hedge).trans hfw)
      let qAway : W → Bool := fun a ↦ if f a = b then false else q a.1
      have hreachEqAway : qAway z = qAway w :=
        reachable_eq_of_edge_constant hhsymm hhirr hr (q := qAway) (by
          intro a haD c hcD hac
          have hfac : f a = f c := hedge a haD c hcD hac
          by_cases hab : f a = b
          · have hcb : f c = b := hfac.symm.trans hab
            simp [qAway, hab, hcb]
          · have hcb : f c ≠ b := by
              intro hcb
              exact hab (hfac.trans hcb)
            simpa [qAway, hab, hcb] using hqOld a haD c hcD hac hab)
      have hreachEq : q z.1 = q w.1 := by
        simpa [qAway, hzb, hfw_ne] using hreachEqAway
      have hdwEq : q d.1 = q w.1 := by
        have hwT := houtT' w hwD hfw_ne
        rcases hdw with hdw | ⟨hdS, hwS, hdwne⟩
        · exact hq d.1 w.1 hdw (Or.inr hwT)
        · rcases hcandidate.2.2.2.2.2.2 q (by
            intro p r hpr hout
            apply hq p r hpr
            rcases hout with hp | hr
            · exact Or.inl (fun hpT ↦ hp (hT'subset hpT))
            · exact Or.inr (fun hrT ↦ hr (hT'subset hrT)))
            hdS hwS (by
              intro heq
              exact hdwne (Subtype.val_injective heq)) with hgar | heq
          · exact hq d.1 w.1 hgar (Or.inr hwT)
          · exact heq
      exact hdwEq.trans hreachEq.symm
    have hxz : q x = q z.1 := by
      exact (congrArg q hdx).symm.trans (htoZ dx hdxD)
    have hyz : q y = q z.1 := by
      exact (congrArg q hdy).symm.trans (htoZ dy hdyD)
    exact hxz.trans hyz.symm
  · apply Finset.card_lt_card
    refine ⟨hT'subset, ?_⟩
    intro hback
    obtain ⟨z, hzD, hzb⟩ := hbother
    exact houtT' z hzD hzb (hback z.property)

/-- A protected clique has a 3-connected leaf torso. -/
theorem exists_protected_leaf_torso
    {g : V → V → Prop} (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hconnected : ConnectedAway g ∅)
    (P : Finset V) (hPcard : P.card ≤ 2) (hPclique : Clique g P)
    (hunprotected : ∃ v, v ∉ P)
    (hneighbors : ∀ v ∉ P, ∃ a b c,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ g v a ∧ g v b ∧ g v c) :
    ∃ T S : Finset V,
      S ⊆ T ∧
      S.card ≤ 2 ∧
      (T \ S).Nonempty ∧
      (∀ ⦃v⦄, v ∈ P → v ∈ T → v ∈ S) ∧
      (∀ ⦃v⦄, v ∈ T → v ∉ S → ∀ ⦃w⦄, g v w → w ∈ T) ∧
      4 ≤ T.card ∧
      ThreeConnected (leafTorso g T S) ∧
      ExternalClique g T S := by
  classical
  have hexists : ∃ n : ℕ, ∃ T S : Finset V,
      LeafCandidate g P T S ∧ T.card = n := by
    refine ⟨Finset.univ.card, Finset.univ, P, ?_, rfl⟩
    exact initial_candidate hconnected P hPcard hPclique hunprotected
  let n := Nat.find hexists
  obtain ⟨T, S, hcandidate, hTcard⟩ := Nat.find_spec hexists
  have hthree : ThreeConnected (leafTorso g T S) := by
    by_contra hnot
    obtain ⟨T', S', hcandidate', hlt⟩ := shrink_candidate hsymm hirr hcandidate hnot
    have hle : n ≤ T'.card := Nat.find_min' hexists
      ⟨T', S', hcandidate', rfl⟩
    dsimp [n] at hle
    omega
  have hfour : 4 ≤ T.card := by
    obtain ⟨v, hv⟩ := hcandidate.2.2.1
    have hvT : v ∈ T := (Finset.mem_sdiff.mp hv).1
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    have hvP : v ∉ P := by
      intro hvP
      exact hvS (hcandidate.2.2.2.1 hvP hvT)
    obtain ⟨a, b, c, hab, hac, hbc, hva, hvb, hvc⟩ := hneighbors v hvP
    have haT := hcandidate.2.2.2.2.1 hvT hvS hva
    have hbT := hcandidate.2.2.2.2.1 hvT hvS hvb
    have hcT := hcandidate.2.2.2.2.1 hvT hvS hvc
    have hva_ne : v ≠ a := by
      intro h
      exact hirr v (h ▸ hva)
    have hvb_ne : v ≠ b := by
      intro h
      exact hirr v (h ▸ hvb)
    have hvc_ne : v ≠ c := by
      intro h
      exact hirr v (h ▸ hvc)
    have hsub : ({v, a, b, c} : Finset V) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hvT
      · exact haT
      · exact hbT
      · exact hcT
    have hcard : ({v, a, b, c} : Finset V).card = 4 := by
      simp [hva_ne, hvb_ne, hvc_ne, hab, hac, hbc]
    rw [← hcard]
    exact Finset.card_le_card hsub
  exact ⟨T, S, hcandidate.1, hcandidate.2.1, hcandidate.2.2.1,
    hcandidate.2.2.2.1, hcandidate.2.2.2.2.1, hfour, hthree,
    hcandidate.2.2.2.2.2.2⟩

#print axioms exists_protected_leaf_torso

end CycleMidpoint
