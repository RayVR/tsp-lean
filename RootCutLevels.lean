import EvenPairing

/-!
# Demand properties

The function `demand` gives the maximum value of `k` on the side of a set without the root `r`.
The complement of a set gives the same `demand`.
A vertex `v ≠ r` with `k v = 0` does not change `demand`.
For two sets, the sum of `demand` is not more than the maximum on their union and intersection or on their two differences.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

theorem level_le (k : V → ℕ) (hv : ¬ (v ∈ A ↔ r ∈ A)) : k v ≤ demand r k A := by
  simpa [demand, hv] using
    le_sup (f := fun w => if (w ∈ A ↔ r ∈ A) then 0 else k w) (mem_univ v)

theorem demand_compl (r : V) (k : V → ℕ) (A : Finset V) :
    demand r k Aᶜ = demand r k A := by
  simp only [demand, mem_compl, not_iff_not]

theorem demand_insert_zero (hvr : v ≠ r) (hk : k v = 0) (A : Finset V) :
    demand r k (insert v A) = demand r k A := by
  refine sup_congr rfl fun w _ => ?_
  by_cases hwv : w = v
  · subst hwv
    simp [hk]
  · simp [mem_insert, hwv, hvr.symm]

private lemma demand_mono_not_mem {B : Finset V} (hB : r ∉ B) (hAB : A ⊆ B) :
    demand r k A ≤ demand r k B := by
  refine Finset.sup_le fun w _ => ?_
  by_cases hw : w ∈ A ↔ r ∈ A
  · simp [hw]
  · have hrA : r ∉ A := fun h => hB (hAB h)
    have hwA : w ∈ A := by tauto
    have hwB : w ∈ B := hAB hwA
    simpa [hw] using level_le k (v := w) (r := r) (A := B) (by simp [hwB, hB])

private lemma exists_mem_demand (hA : r ∉ A) (hpos : demand r k A ≠ 0) :
    ∃ u ∈ A, demand r k A = k u := by
  obtain ⟨u, -, hu⟩ :=
    exists_mem_eq_sup univ ⟨r, mem_univ r⟩ fun w => if (w ∈ A ↔ r ∈ A) then 0 else k w
  change demand r k A = if (u ∈ A ↔ r ∈ A) then 0 else k u at hu
  by_cases h : u ∈ A ↔ r ∈ A
  · rw [if_pos h] at hu
    exact absurd hu hpos
  · have huA : u ∈ A := by tauto
    rw [if_neg h] at hu
    exact ⟨u, huA, hu⟩

private lemma demand_skew_not_mem {B : Finset V} (hA : r ∉ A) (hB : r ∉ B) :
    demand r k A + demand r k B ≤
      max (demand r k (A ∪ B) + demand r k (A ∩ B))
        (demand r k (A \ B) + demand r k (B \ A)) := by
  have hAB : r ∉ A ∪ B := by simp [hA, hB]
  by_cases h0A : demand r k A = 0
  · have h := demand_mono_not_mem (k := k) hAB subset_union_right
    omega
  by_cases h0B : demand r k B = 0
  · have h := demand_mono_not_mem (k := k) hAB subset_union_left
    omega
  obtain ⟨u, huA, hu⟩ := exists_mem_demand hA h0A
  obtain ⟨v, hvB, hv⟩ := exists_mem_demand hB h0B
  have hAnB : r ∉ A ∩ B := fun h => hA (mem_inter.mp h).1
  have hAsB : r ∉ A \ B := fun h => hA (mem_sdiff.mp h).1
  have hBsA : r ∉ B \ A := fun h => hB (mem_sdiff.mp h).1
  by_cases huB : u ∈ B
  · have h1 : k u ≤ demand r k (A ∩ B) :=
      level_le k (by simp [mem_inter, huA, huB, hAnB])
    have h2 : k v ≤ demand r k (A ∪ B) :=
      level_le k (by simp [mem_union, hvB, hAB])
    omega
  by_cases hvA : v ∈ A
  · have h1 : k u ≤ demand r k (A ∪ B) :=
      level_le k (by simp [mem_union, huA, hAB])
    have h2 : k v ≤ demand r k (A ∩ B) :=
      level_le k (by simp [mem_inter, hvA, hvB, hAnB])
    omega
  · have h1 : k u ≤ demand r k (A \ B) :=
      level_le k (by simp [mem_sdiff, huA, huB, hAsB])
    have h2 : k v ≤ demand r k (B \ A) :=
      level_le k (by simp [mem_sdiff, hvB, hvA, hBsA])
    omega

private lemma demand_skew_symm {B : Finset V}
    (h : demand r k B + demand r k A ≤
      max (demand r k (B ∪ A) + demand r k (B ∩ A))
        (demand r k (B \ A) + demand r k (A \ B))) :
    demand r k A + demand r k B ≤
      max (demand r k (A ∪ B) + demand r k (A ∩ B))
        (demand r k (A \ B) + demand r k (B \ A)) := by
  rw [union_comm, inter_comm] at h
  omega

private lemma demand_skew_compl_left {B : Finset V}
    (h : demand r k Aᶜ + demand r k B ≤
      max (demand r k (Aᶜ ∪ B) + demand r k (Aᶜ ∩ B))
        (demand r k (Aᶜ \ B) + demand r k (B \ Aᶜ))) :
    demand r k A + demand r k B ≤
      max (demand r k (A ∪ B) + demand r k (A ∩ B))
        (demand r k (A \ B) + demand r k (B \ A)) := by
  have h1 : Aᶜ ∪ B = (A \ B)ᶜ := by ext x; simp; tauto
  have h2 : Aᶜ ∩ B = B \ A := by ext x; simp [and_comm]
  have h3 : Aᶜ \ B = (A ∪ B)ᶜ := by ext x; simp
  have h4 : B \ Aᶜ = A ∩ B := by ext x; simp [and_comm]
  rw [h1, h2, h3, h4, demand_compl, demand_compl, demand_compl] at h
  omega

theorem demand_skew (r : V) (k : V → ℕ) (A B : Finset V) :
    demand r k A + demand r k B ≤
      max (demand r k (A ∪ B) + demand r k (A ∩ B))
        (demand r k (A \ B) + demand r k (B \ A)) := by
  by_cases hA : r ∈ A <;> by_cases hB : r ∈ B
  · apply demand_skew_compl_left
    apply demand_skew_symm
    apply demand_skew_compl_left
    exact demand_skew_not_mem (by simp [hB]) (by simp [hA])
  · apply demand_skew_compl_left
    exact demand_skew_not_mem (by simp [hA]) hB
  · apply demand_skew_symm
    apply demand_skew_compl_left
    exact demand_skew_not_mem (by simp [hB]) hA
  · exact demand_skew_not_mem hA hB

end
end RailBridge.Uniform

/-!
# Legal pair at a vertex

A tight set without `v` that contains `tip g v a` is a blocker.
The union of two blockers is a blocker by `demand_skew`, `border_submod` and `border_posi`.
A blocker of maximum size does not contain all tips at `v`.
Some edge `b` has its other end in no blocker. The operation `reroute g v a b` preserves `supports`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

omit [DecidableEq E] in
private def blocker (g : E → V × V) (v r : V) (k : V → ℕ) (a : E) (A : Finset V) : Prop :=
  v ∉ A ∧ tip g v a ∈ A ∧ (border g A).card = 2 * demand r k A

omit [DecidableEq E] in
theorem border_compl (g : E → V × V) (A : Finset V) :
    border g Aᶜ = border g A := by
  ext e
  simp only [mem_border, mem_compl, not_iff_not]

#print axioms border_compl

omit [DecidableEq E] in
private lemma blocker_union {B : Finset V} (hg : supports g r k) (ha : a ∈ border g {v})
    (hA : blocker g v r k a A) (hB : blocker g v r k a B) :
    blocker g v r k a (A ∪ B) := by
  obtain ⟨hvA, htaA, hcardA⟩ := hA
  obtain ⟨hvB, htaB, hcardB⟩ := hB
  refine ⟨by simp [hvA, hvB], mem_union_left B htaA, ?_⟩
  have hskew := demand_skew r k A B
  have hsub := border_submod g A B
  have hposi := border_posi ha hvA hvB htaA htaB
  have hu := (hg (A ∪ B)).1
  have hi := (hg (A ∩ B)).1
  have hs1 := (hg (A \ B)).1
  have hs2 := (hg (B \ A)).1
  omega

omit [DecidableEq E] in
private lemma blocker_missing_tip (hg : supports g r k) (hvr : v ≠ r) (hk : k v = 0)
    (ha : a ∈ border g {v}) (hA : blocker g v r k a A) :
    ∃ b ∈ border g {v}, tip g v b ∉ A := by
  by_contra hall
  push_neg at hall
  obtain ⟨hvA, htaA, hcardA⟩ := hA
  have hsub : border g (insert v A) ⊆ border g A := by
    intro e he
    by_cases hev : e ∈ border g {v}
    · have hte : tip g v e ∈ A := hall e hev
      rcases (tip_edge hev).2 with hge | hge <;>
        simp [mem_border, hge, hte] at he
    · simp only [mem_border, mem_singleton, not_not] at hev
      simp only [mem_border, mem_insert] at he ⊢
      by_cases h1 : (g e).1 = v
      · have h2 : (g e).2 = v := hev.mp h1
        simp [h1, h2] at he
      · have h2 : (g e).2 ≠ v := fun h => h1 (hev.mpr h)
        simpa [h1, h2] using he
  have haM : a ∈ border g A := by
    rcases (tip_edge ha).2 with hga | hga <;>
      simp [mem_border, hga, hvA, htaA]
  have haI : a ∉ border g (insert v A) := by
    rcases (tip_edge ha).2 with hga | hga <;>
      simp [mem_border, hga, htaA]
  have hlt : (border g (insert v A)).card < (border g A).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => haI (h.symm ▸ haM)⟩)
  have hsupp := (hg (insert v A)).1
  rw [demand_insert_zero hvr hk A] at hsupp
  omega

private lemma exists_partner (hg : supports g r k) (hvr : v ≠ r) (hk : k v = 0)
    (hdeg : 2 ≤ (border g {v}).card) (ha : a ∈ border g {v}) :
    ∃ b ∈ border g {v}, a ≠ b ∧ ∀ A, blocker g v r k a A → tip g v b ∉ A := by
  classical
  let B : Finset (Finset V) := univ.filter (blocker g v r k a)
  by_cases hne : B.Nonempty
  · obtain ⟨M, hM, hmax⟩ := exists_max_image B Finset.card hne
    have hMb : blocker g v r k a M := (mem_filter.mp hM).2
    obtain ⟨b, hb, htb⟩ := blocker_missing_tip hg hvr hk ha hMb
    have hab : a ≠ b := fun h => htb (h ▸ hMb.2.1)
    refine ⟨b, hb, hab, fun A hA htbA => ?_⟩
    have hMA : blocker g v r k a (M ∪ A) := blocker_union hg ha hMb hA
    have hle : (M ∪ A).card ≤ M.card := hmax (M ∪ A) (mem_filter.mpr ⟨mem_univ _, hMA⟩)
    have heq : M = M ∪ A := eq_of_subset_of_card_le subset_union_left hle
    exact htb (heq.symm ▸ mem_union_right M htbA)
  · have hpos : 0 < ((border g {v}).erase a).card := by
      rw [card_erase_of_mem ha]
      omega
    obtain ⟨b, hb⟩ := card_pos.mp hpos
    obtain ⟨hba, hbv⟩ := mem_erase.mp hb
    refine ⟨b, hbv, hba.symm, fun A hA => ?_⟩
    exact (hne ⟨A, mem_filter.mpr ⟨mem_univ A, hA⟩⟩).elim

private lemma supports_reroute_not_mem (hg : supports g r k)
    (ha : a ∈ border g {v}) (hb : b ∈ border g {v}) (hab : a ≠ b)
    (havoid : ∀ A, blocker g v r k a A → tip g v b ∉ A) (hv : v ∉ A) :
    2 * demand r k A ≤ (border (reroute g v a b) A).card ∧
      Even (border (reroute g v a b) A).card := by
  obtain ⟨hle, m, hm⟩ := hg A
  have hcnt := reroute_count ha hb hab hv
  by_cases hboth : tip g v a ∈ A ∧ tip g v b ∈ A
  · rw [if_pos hboth] at hcnt
    have hne : (border g A).card ≠ 2 * demand r k A :=
      fun hcard => havoid A ⟨hv, hboth.1, hcard⟩ hboth.2
    exact ⟨by omega, m - 1, by omega⟩
  · rw [if_neg hboth, add_zero] at hcnt
    exact ⟨by omega, m, by omega⟩

theorem legal_pair (hg : supports g r k) (hvr : v ≠ r) (hk : k v = 0)
    (hdeg : 2 ≤ (border g {v}).card) :
    ∃ a ∈ border g {v}, ∃ b ∈ border g {v}, a ≠ b ∧ supports (reroute g v a b) r k := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (border g {v}).card)
  obtain ⟨b, hb, hab, havoid⟩ := exists_partner hg hvr hk hdeg ha
  refine ⟨a, ha, b, hb, hab, fun A => ?_⟩
  by_cases hv : v ∈ A
  · have h := supports_reroute_not_mem hg ha hb hab havoid (A := Aᶜ) (by simp [hv])
    simpa [demand_compl, border_compl] using h
  · exact supports_reroute_not_mem hg ha hb hab havoid hv

end
end RailBridge.Uniform

/-!
# Minimum limits from `supports`

Let `m` be the minimum level for active vertices other than the root. Each nonempty cut has `2m` or more edges.
A change of `k` to `0` at one vertex keeps `supports g r k`.
For each vertex `v ≠ r`, `2 * k v` is not more than `(border g {v}).card`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

omit [DecidableEq E] in
theorem support_lower {m : ℕ} (hg : supports g r k)
    (hl : ∀ u, u ≠ r → border g {u} ≠ ∅ → m ≤ k u)
    (A : Finset V) (hA : 0 < (border g A).card) : 2 * m ≤ (border g A).card := by
  obtain ⟨e, he⟩ := card_pos.mp hA
  have hcross : ¬ ((g e).1 ∈ A ↔ (g e).2 ∈ A) := mem_border.mp he
  have hne : (g e).1 ≠ (g e).2 := fun h => hcross (by rw [h])
  have ⟨u, huA, heu⟩ : ∃ u, ¬ (u ∈ A ↔ r ∈ A) ∧ e ∈ border g {u} := by
    by_cases h1 : (g e).1 ∈ A ↔ r ∈ A
    · refine ⟨(g e).2, fun h2 => hcross (h1.trans h2.symm), ?_⟩
      simp [mem_border, hne]
    · refine ⟨(g e).1, h1, ?_⟩
      simp [mem_border, hne.symm]
  have hur : u ≠ r := fun h => huA (by rw [h])
  have hmk : m ≤ k u := hl u hur (Nonempty.ne_empty ⟨e, heu⟩)
  have hkd : k u ≤ demand r k A := level_le k huA
  have hcard : 2 * demand r k A ≤ (border g A).card := (hg A).1
  omega

omit [DecidableEq E] in
theorem support_drop (hg : supports g r k) (v : V) :
    supports g r (Function.update k v 0) := by
  intro A
  refine ⟨?_, (hg A).2⟩
  have hdem : demand r (Function.update k v 0) A ≤ demand r k A := by
    refine Finset.sup_le fun w _ => ?_
    by_cases hw : w ∈ A ↔ r ∈ A
    · simp [hw]
    · rw [if_neg hw]
      by_cases hwv : w = v
      · rw [hwv, Function.update_self]
        exact Nat.zero_le _
      · rw [Function.update_of_ne hwv]
        exact level_le k hw
  have hcard : 2 * demand r k A ≤ (border g A).card := (hg A).1
  omega

omit [DecidableEq E] in
theorem level_star (hg : supports g r k) (hvr : v ≠ r) :
    2 * k v ≤ (border g {v}).card := by
  have hkv : k v ≤ demand r k {v} := level_le k (by simp [hvr.symm])
  have hcard : 2 * demand r k {v} ≤ (border g {v}).card := (hg {v}).1
  omega

end
end RailBridge.Uniform
