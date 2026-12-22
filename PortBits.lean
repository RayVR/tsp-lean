import PortLabels

/-!
# Bit labels at four ports

One comparison joins the two possible labels at a monochromatic root.
Each other state extends without a comparison.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J]
    {g : E → Option V × Option V} {e : Fin 4 → E} {b : Fin 4 → V} {r : V}
    {x : Fin 3 → E → Bool} {l : V → J} {f : Fin 3 × Bool → V → V}

omit [Fintype J]

/-- At most one comparison extends all six color labels through the root. -/
theorem port_bits (hg : Quartic g) (he : Ports g e)
    (hb : ∀ j, g (e j) = (none,some (b j)) ∨ g (e j) = (some (b j),none))
    (hx : ∀ i, Parity g (x i))
    (hf : ∀ j, Respects (interior g r) l (color (x j.1) j.2) (f j))
    (hmono : ∀ i k c d, (∀ j, x i (e j) = c) → (∀ j, x k (e j) = d) → i = k)
    (s : V) :
    ∃ D : Finset ((Fin 3 × Bool) × V × V), D.card ≤ 1 ∧
      (D.Nonempty → (univ.filter fun j => l (b j) = l s).card ≤ 2 ∧
        ∃ i c, ∀ j, x i (e j) = c) ∧
      ∀ F : Fin 3 × Bool → V → ZMod 2,
        (∀ i u v, f i u = f i v → F i u = F i v) →
        (∀ d ∈ D, F d.1 d.2.1 = F d.1 d.2.2) →
        ∀ j : Fin 3 × Bool, ∃ z : Option V → ZMod 2,
          Flat g (color (x j.1) j.2) z ∧ ∀ v, z (some v) = F j v := by
  let A : Fin 3 × Bool → Finset V := fun j =>
    (univ.filter fun q => x j.1 (e q) = j.2).image b
  let Bad : Fin 3 × Bool → Prop := fun j => 1 < ((A j).image (f j)).card
  have hroot (j : Fin 3 × Bool) (z : Option V → Bool)
      (hz : Flat g (color (x j.1) j.2) z) (u : V) (hu : u ∈ A j) :
      z (some u) = z none := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    have hcolor : e q ∈ color (x j.1) j.2 := by
      simpa [color] using (mem_filter.mp hq).2
    have hflat := hz (e q) hcolor
    rcases hb q with h | h
    · simpa [h] using hflat.symm
    · simpa [h] using hflat
  have htwo (j : Fin 3 × Bool) (hj : Bad j) :
      ((A j).image (f j)).card = 2 ∧
        (∀ q, e q ∈ color (x j.1) j.2) ∧
        ∀ u : V, (univ.filter fun q => l (b q) = l u).card ≤ 2 := by
    apply two_port_labels he hb (even_color (hx j.1) hg j.2) (hf j)
      (A := A j)
    · intro z hz u hu v hv
      exact (hroot j z hz u hu).trans (hroot j z hz v hv).symm
    · exact hj
  have hunique {j k : Fin 3 × Bool} (hj : Bad j) (hk : Bad k) : j = k := by
    obtain ⟨_,hjroot,_⟩ := htwo j hj
    obtain ⟨_,hkroot,_⟩ := htwo k hk
    have hi : j.1 = k.1 := hmono j.1 k.1 j.2 k.2
      (fun q => by simpa [color] using (mem_filter.mp (hjroot q)).2)
      (fun q => by simpa [color] using (mem_filter.mp (hkroot q)).2)
    have hc : j.2 = k.2 := by
      have h₁ := (mem_filter.mp (hjroot 0)).2
      have h₂ := (mem_filter.mp (hkroot 0)).2
      simp only [color, mem_univ, true_and] at h₁ h₂
      rw [hi] at h₁
      exact h₁.symm.trans h₂
    exact Prod.ext hi hc
  by_cases hex : ∃ j, Bad j
  · obtain ⟨j,hj⟩ := hex
    have hnle : ¬ ((A j).image (f j)).card ≤ 1 := not_le_of_gt hj
    have hpairs : ∃ p ∈ (A j).image (f j), ∃ q ∈ (A j).image (f j), p ≠ q := by
      by_contra! h
      exact hnle (card_le_one.mpr fun p hp q hq => h p hp q hq)
    obtain ⟨p,hp,q,hq,hpq⟩ := hpairs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨v,hv,hfv⟩ := mem_image.mp hq
    have huv : f j u ≠ f j v := by simpa [hfv] using hpq
    let D : Finset ((Fin 3 × Bool) × V × V) := {(j,u,v)}
    refine ⟨D, by simp [D], ?_, ?_⟩
    · intro _
      obtain ⟨_,hports,hparts⟩ := htwo j hj
      refine ⟨hparts s, j.1, j.2, ?_⟩
      exact fun q => by simpa [color] using (mem_filter.mp (hports q)).2
    · intro F hF hD k
      have hcompare : F j u = F j v := hD (j,u,v) (by simp [D])
      let w : V := if h : (A k).Nonempty then h.choose else s
      let z : Option V → ZMod 2 := Option.elim' (F k w) (F k)
      refine ⟨z, ?_, fun _ => rfl⟩
      intro a ha
      by_cases har : a ∈ star g none
      · rw [← he.2] at har
        obtain ⟨t,_,rfl⟩ := mem_image.mp har
        have ht : b t ∈ A k := by
          apply mem_image.mpr
          refine ⟨t, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
          simpa [color] using (mem_filter.mp ha).2
        have hw : w ∈ A k := by
          dsimp only [w]
          split
          · exact Classical.choose_spec ‹(A k).Nonempty›
          · exfalso
            exact ‹¬(A k).Nonempty› ⟨b t,ht⟩
        have hAw : F k w = F k (b t) := by
          by_cases hk : Bad k
          · have hkj : k = j := hunique hk hj
            subst k
            have himage : (A j).image (f j) = {f j u, f j v} := by
              apply (eq_of_subset_of_card_le ?_ ?_).symm
              · simp only [insert_subset_iff, singleton_subset_iff]
                exact ⟨mem_image.mpr ⟨u,hu,rfl⟩,mem_image.mpr ⟨v,hv,rfl⟩⟩
              · rw [(htwo j hj).1, card_pair huv]
            have fw : f j w = f j u ∨ f j w = f j v := by
              have hm : f j w ∈ ({f j u, f j v} : Finset V) := by
                rw [← himage]
                exact mem_image.mpr ⟨w,hw,rfl⟩
              simpa only [mem_insert,mem_singleton] using hm
            have ft : f j (b t) = f j u ∨ f j (b t) = f j v := by
              have hm : f j (b t) ∈ ({f j u, f j v} : Finset V) := by
                rw [← himage]
                exact mem_image.mpr ⟨b t,ht,rfl⟩
              simpa only [mem_insert,mem_singleton] using hm
            rcases fw with fw | fw <;> rcases ft with ft | ft
            · exact (hF j w u fw).trans (hF j (b t) u ft).symm
            · exact (hF j w u fw).trans (hcompare.trans (hF j (b t) v ft).symm)
            · exact (hF j w v fw).trans (hcompare.symm.trans (hF j (b t) u ft).symm)
            · exact (hF j w v fw).trans (hF j (b t) v ft).symm
          · have hcard : ((A k).image (f k)).card ≤ 1 := Nat.le_of_not_gt hk
            have heq : f k w = f k (b t) := card_le_one.mp hcard (f k w)
              (mem_image.mpr ⟨w,hw,rfl⟩) (f k (b t))
              (mem_image.mpr ⟨b t,ht,rfl⟩)
            exact hF k w (b t) heq
        rcases hb t with h | h <;> simp [z,h,hAw]
      · have hint := (hf k).1 a ha
        rcases hga : g a with ⟨_|p,_|q⟩ <;>
          simp [star,hga,interior] at har hint ⊢
        exact hF k p q hint
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro F hF _ k
    let w : V := if h : (A k).Nonempty then h.choose else s
    let z : Option V → ZMod 2 := Option.elim' (F k w) (F k)
    refine ⟨z, ?_, fun _ => rfl⟩
    intro a ha
    by_cases har : a ∈ star g none
    · rw [← he.2] at har
      obtain ⟨t,_,rfl⟩ := mem_image.mp har
      have ht : b t ∈ A k := by
        apply mem_image.mpr
        refine ⟨t, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        simpa [color] using (mem_filter.mp ha).2
      have hw : w ∈ A k := by
        dsimp only [w]
        split
        · exact Classical.choose_spec ‹(A k).Nonempty›
        · exfalso
          exact ‹¬(A k).Nonempty› ⟨b t,ht⟩
      have hk : ¬ Bad k := fun hk => hex ⟨k,hk⟩
      have hcard : ((A k).image (f k)).card ≤ 1 := Nat.le_of_not_gt hk
      have heq : f k w = f k (b t) := card_le_one.mp hcard (f k w)
        (mem_image.mpr ⟨w,hw,rfl⟩) (f k (b t))
        (mem_image.mpr ⟨b t,ht,rfl⟩)
      have hAw := hF k w (b t) heq
      rcases hb t with h | h <;> simp [z,h,hAw]
    · have hint := (hf k).1 a ha
      rcases hga : g a with ⟨_|p,_|q⟩ <;>
        simp [star,hga,interior] at har hint ⊢
      exact hF k p q hint

#print axioms port_bits
end
end RailBridge.Paired
