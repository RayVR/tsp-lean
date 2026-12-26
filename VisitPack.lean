import VisitRank

/-!
# Two connected rows and a reserve on the ordinary vertices

The two rows can prescribe their degrees at the repeated vertex.
Each further edge has one common budget across all three connections.
-/

namespace CutParityLaw.Six
open Finset RailBridge RailBridge.Uniform
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Fin 4 → V} {x : V} {b : E → ℕ} {c : Fin 4 → ℕ}

variable [Fintype V]

/-- The first two sets connect all vertices. The reserve connects them
after the addition of one temporary arm at the repeated vertex. -/
theorem visit_pack (hall : Connected g univ) (h : ∀ e ∈ border g {x}, b e = 1)
    (hx : loadCut g a b c {x} = 4) (hc : ∑ j, c j = 6)
    (hcut : Away g a b c x) (hev : ∀ S, Even (loadCut g a b c S)) {k l : ℕ}
    (hk : k ∈ Set.Icc 1 2) (hl : l ∈ Set.Icc 1 2) (ht : (border g {x}).card = k + l) :
    ∃ (d : E) (A B R : Finset E), d ∈ border g {x} ∧
      Connected g A ∧ Connected g B ∧ Connected g ({d} ∪ R) ∧
      (A ∩ border g {x}).card = k ∧ Disjoint R (border g {x}) ∧
      ∀ e, (decide (e ∈ A)).toNat + (decide (e ∈ B)).toNat + (decide (e ∈ R)).toNat ≤
        b e := by
  obtain ⟨A,B,hu,hd,ha,hb,hs⟩ := split_arms h hx hcut hev hk hl ht
  have h₁ : A ⊆ border g {x} := hu ▸ subset_union_left
  have h₂ : B ⊆ border g {x} := hu ▸ subset_union_right
  obtain ⟨d,hda⟩ := card_pos.mp (show 0 < A.card from ha.symm ▸ hk.1)
  have hdx := h₁ hda
  haveI : Nonempty V := ⟨x⟩
  let S : Fin 3 → Finset E := ![{d},A,B]
  obtain ⟨F,hc',hf⟩ := (repair_counts_iff (g := fun _ : Fin 3 => g)
    (S := S) (b := fun e => if e ∈ border g {x} then 0 else b e)
    (fun _ => hall)).mp (visit_rank h hx hc hdx hs)
  simp only [RailBridge.copies,Fin.sum_univ_three] at hf
  have hfree (e) (he : e ∈ border g {x}) : e ∉ F 0 ∧ e ∉ F 1 ∧ e ∉ F 2 := by
    simpa [he,and_assoc] using hf e
  refine ⟨d,A ∪ F 1,B ∪ F 2,F 0,hdx,hc' 1,hc' 2,hc' 0,?_,?_,?_⟩
  · suffices (A ∪ F 1) ∩ border g {x} = A by rwa [this]
    ext e
    rw [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right (hfree e h.2).2.1,fun he => ⟨Or.inl he,h₁ he⟩⟩
  · exact disjoint_left.mpr fun e he he' => (hfree e he').1 he
  intro e
  by_cases he : e ∈ border g {x}
  · obtain ⟨h₀,h₁',h₂'⟩ := hfree e he
    rw [h _ he]
    rcases mem_union.mp (hu.symm ▸ he : e ∈ A ∪ B) with ht'|ht'
    · simp [ht',disjoint_left.mp hd ht',h₀,h₁',h₂']
    simp [ht',disjoint_right.mp hd ht',h₀,h₁',h₂']
  have h₀ (q : Prop) [Decidable q] : (decide q).toNat = if q then 1 else 0 := by
    by_cases hq : q <;> simp [hq]
  have he' := hf e
  rw [if_neg he] at he'
  simp only [h₀,mem_union,mt (@h₁ e) he,mt (@h₂ e) he,false_or]
  omega

#print axioms visit_pack


omit [Fintype V] in
theorem star_cross (g : E → V × V) (x : V) (T : Finset E) :
    crossing g (fun e => (decide (e ∈ T)).toNat) (fun v => decide (v = x)) =
      (T ∩ border g {x}).card := by
  have hx (e) : (decide (e ∈ T)).toNat = if e ∈ T then 1 else 0 := by
    by_cases ht : e ∈ T <;> simp [ht]
  simp only [crossing,hx,← ite_and,sum_boole,Nat.cast_id]
  congr 1
  ext
  simp [and_comm]

/-- The required degree at the repeated vertex makes the temporary
arm unavailable for parity correction. -/
theorem visit_repair {A R : Finset E} {d : E} (hd : d ∈ border g {x})
    (hR : Connected g ({d} ∪ R)) (hdis : Disjoint R (border g {x}))
    (a : Fin 4 → V) (q : Pattern)
    (hA : (A ∩ border g {x}).card + pins q ((fun v => decide (v = x)) ∘ a) = 2) :
    ∃ D ⊆ R, ∀ z, Even (crossing g (fun e => (decide (e ∈ A)).toNat +
      (decide (e ∈ D)).toNat) z + pins q (z ∘ a)) := by
  obtain ⟨D,hs,he⟩ := split_reserve hR A a q
  refine ⟨D,fun e h => ?_,he⟩
  rcases mem_union.mp (hs h) with h'|h'
  · obtain rfl := mem_singleton.mp h'
    have hi : D ∩ border g {x} = {e} := by
      apply Subset.antisymm
      · intro b hb
        obtain ⟨h₁,h₂⟩ := mem_inter.mp hb
        exact (mem_union.mp (hs h₁)).resolve_right fun w => disjoint_left.mp hdis w h₂
      exact singleton_subset_iff.mpr (mem_inter.mpr ⟨h,hd⟩)
    have hp := he (fun v => decide (v = x))
    have hadd (z) : crossing g (fun e => (decide (e ∈ A)).toNat + (decide (e ∈ D)).toNat) z =
        crossing g (fun e => (decide (e ∈ A)).toNat) z +
          crossing g (fun e => (decide (e ∈ D)).toNat) z := by
      simp only [crossing,ite_add_zero,sum_add_distrib]
    rw [hadd,star_cross,star_cross,hi,card_singleton] at hp
    obtain ⟨m,hm⟩ := hp
    omega
  exact h'

#print axioms visit_repair

end
end CutParityLaw.Six
