import MarkedAtoms
import CycleMidpoint.Blocks
import Prescribed.Separators
import CycleTours
import IncidenceFlow

/-!
# A matching to join at most three cycles

Choose the last connector across a cut of size at least six.
It can avoid the ends of the first connector and one more vertex.
-/

namespace RailBridge.FactorBridges
open Finset Uniform Paired CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A K : Finset E}

omit [Fintype V] [DecidableEq E] in
theorem one_border (g : E → V × V) (u : V) : border g {u} = star g u := by
  ext e
  simp [Paired.star]

omit [Fintype V] in
theorem factor_card (A S : Finset E) : (A ∩ S).card + (Aᶜ ∩ S).card = S.card := by
  rw [inter_comm A,inter_comm _ S,← sdiff_eq_inter_compl,card_inter_add_card_sdiff]

omit [Fintype V] in
theorem other_factor (hg : Quartic g) (ha : ∀ v, (A ∩ star g v).card = 2) :
    ∀ v, (Aᶜ ∩ star g v).card = 2 := by
  intro v
  have := factor_card A (star g v)
  rw [ha,hg.degree] at this
  omega

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem last_join {e f : E} (hc : Connected g (insert e A))
    (z : V → Bool) (hz : ∀ d ∈ A, z (g d).1 = z (g d).2) (hf : z (g f).1 ≠ z (g f).2) :
    Connected g (insert f A) := by
  intro y hy i j
  have h (d) (hd : d ∈ A) := hy d (mem_insert_of_mem hd)
  by_cases he : y (g e).1 = y (g e).2
  · exact hc y (by simpa only [forall_mem_insert] using And.intro he h) i j
  have he' : z (g e).1 ≠ z (g e).2 := fun he' =>
    hf (hc z (by simpa only [forall_mem_insert] using And.intro he' hz) _ _)
  have hall := hc (fun v => Bool.xor (y v) (z v)) (by
    intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact (show ∀ a b c d : Bool, a ≠ b → c ≠ d → Bool.xor a c = Bool.xor b d by decide) _ _ _ _ he he'
    · simp only [h d hd,hz d hd])
  have hdiff := hall (g f).1 (g f).2
  exact (hf ((show ∀ a b c d : Bool, a = b → Bool.xor a c = Bool.xor b d → c = d by decide)
    _ _ _ _ (hy f (mem_insert_self f A)) hdiff)).elim

omit [Fintype V] in
private theorem cut_avoids_single {U : Finset V}
    (ha : ∀ v, (A ∩ star g v).card = 2)
    (hU : U.Nonempty) (hz : ∀ d ∈ A, (g d).1 ∈ U ↔ (g d).2 ∈ U) : 2 ≤ U.card := by
  by_contra! h
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show U.card = 1 by have := card_pos.mpr hU; omega)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (A ∩ star g u).card by rw [ha]; decide)
  rw [← one_border] at he
  exact mem_border.mp (mem_inter.mp he).2 (hz _ (mem_inter.mp he).1)

private theorem avoid_three (hg : Quartic g) (h6 : SixCuts g)
    (hl' : ∀ a, (g a).1 ≠ (g a).2)
    (ha : ∀ v, (A ∩ star g v).card = 2) {e d : E} (he : e ∈ Aᶜ)
    (hc : Connected g (insert d (insert e A))) (hn : ¬ Connected g (insert e A))
    (w : V) :
    ∃ f ∈ Aᶜ, f ∉ star g (g e).1 ∧ f ∉ star g (g e).2 ∧ f ∉ star g w ∧
      Connected g (insert f (insert e A)) := by
  unfold Connected at hn
  simp only [not_forall, exists_prop] at hn
  obtain ⟨z,hz,i,j,hij⟩ := hn
  let U := univ.filter fun v => z v = z i
  have hu (d) (hd : d ∈ insert e A) : (g d).1 ∈ U ↔ (g d).2 ∈ U := by simp [U,hz d hd]
  have hh := h6 U (cut_avoids_single ha ⟨i, by simp [U]⟩ (fun x h => hu x (mem_insert_of_mem h)))
    (cut_avoids_single ha ⟨j,by simp [U,Ne.symm hij]⟩
      (fun x h => by simpa only [mem_compl] using not_congr (hu x (mem_insert_of_mem h))))
  rw [← card_border_boundary] at hh
  let C := (Aᶜ ∩ star g (g e).1) ∪ (Aᶜ ∩ star g (g e).2) ∪ (Aᶜ ∩ star g w)
  have h₁ := other_factor hg ha
  have hl := hl' e
  have hx : C.card ≤ 5 := by
    apply (card_union_le _ _).trans
    have h := card_union_add_card_inter (Aᶜ ∩ star g (g e).1) (Aᶜ ∩ star g (g e).2)
    have hp : 0 < ((Aᶜ ∩ star g (g e).1) ∩ (Aᶜ ∩ star g (g e).2)).card :=
      card_pos.mpr ⟨e,by simp [he,Paired.star,hl,Ne.symm hl]⟩
    rw [h₁,h₁] at h
    rw [h₁ w]
    omega
  have nh : ¬ border g U ⊆ C := fun h => by have := card_le_card h; omega
  obtain ⟨f,hf,hf'⟩ := not_subset.mp nh
  have hfA : f ∈ Aᶜ := mem_compl.mpr fun h => mem_border.mp hf (hu _ (mem_insert_of_mem h))
  simp only [C,mem_union,mem_inter,hfA,true_and,not_or] at hf'
  exact ⟨f,hfA,hf'.1.1,hf'.1.2,hf'.2,last_join hc z hz fun h => mem_border.mp hf (by simp [U,h])⟩


omit [Fintype V] in
private theorem free_neighbor (hg : Quartic g)
    (ha : ∀ v, (A ∩ star g v).card = 2) {e : E} (he : e ∈ Aᶜ)
    (hl : ∀ a, (g a).1 ≠ (g a).2) :
    ∃ w, ∀ x ∈ Aᶜ ∩ star g (g e).1, x ≠ e → ∀ v, v ≠ (g e).1 → x ∈ star g v → v = w := by
  let S := Aᶜ ∩ star g (g e).1
  have heS : e ∈ S := mem_inter.mpr ⟨he,star_left hl e⟩
  have hS : (S.erase e).card = 1 := by rw [card_erase_of_mem heS,other_factor hg ha]
  obtain ⟨d,hd⟩ := card_eq_one.mp hS
  have h₁ := mem_inter.mp (show d ∈ S from mem_of_mem_erase (hd.symm ▸ mem_singleton_self d))
  rcases (star_iff hl).mp h₁.2 with h₁|h₁
  · refine ⟨(g d).2,fun x hx hne v hv h => ?_⟩
    obtain rfl : x = d := mem_singleton.mp (hd ▸ mem_erase.mpr ⟨hne,hx⟩)
    exact ((star_iff hl).mp h).resolve_left (fun eq => hv (eq.symm.trans h₁)) |>.symm
  · refine ⟨(g d).1,fun x hx hne v hv h => ?_⟩
    obtain rfl : x = d := mem_singleton.mp (hd ▸ mem_erase.mpr ⟨hne,hx⟩)
    exact ((star_iff hl).mp h).resolve_right (fun eq => hv (eq.symm.trans h₁)) |>.symm

/-- Two connectors suffice. They have distinct ends, and one end has
no unused edge of the other factor to any of the other ends. -/
theorem find_connectors (hg : Quartic g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (ha : ∀ v, (A ∩ star g v).card = 2) (hr : repairRank g A univ ≤ 2) :
    ∃ K ⊆ Aᶜ, K.card ≤ 2 ∧ Connected g (A ∪ K) ∧ (∀ v, (K ∩ star g v).card ≤ 1) ∧
      (K.card = 2 → ∃ u ∈ vertices g K, ∀ v ∈ vertices g K, v ≠ u →
        ∀ x ∈ star g v ∩ star g u, x ∈ A ∨ x ∈ K) := by
  have hall := connected_of_four_cuts hg.cuts
  obtain ⟨C,hc,hcost⟩ := fee_attained (w := fun _ => 1) (X := A) hall
  have hsz : C.card ≤ 2 := by
    have h := repairRank_eq_fee hall A univ
    simp only [compl_univ,union_empty,hcost,sum_const,nsmul_eq_mul,mul_one] at h
    have heq : repairRank g A univ = C.card := by exact_mod_cast h
    omega
  by_cases h : Connected g A
  · exact ⟨∅,empty_subset _,by simp,by simpa using h,by simp,by simp⟩
  have hex : ¬ C ⊆ A := fun hs => h (connected_mono hc (union_subset Subset.rfl hs))
  obtain ⟨e,he,he'⟩ := not_subset.mp hex
  have heB : e ∈ Aᶜ := mem_compl.mpr he'
  by_cases h₁ : Connected g (insert e A)
  · exact ⟨{e},singleton_subset_iff.mpr heB,by simp,by rwa [union_comm,← insert_empty_eq,insert_union,empty_union],
      fun _ => (card_le_card inter_subset_left).trans (by simp),by simp⟩
  have hh : (C.erase e).card = 1 := by
    have hs := card_erase_of_mem he
    have h0 : C.erase e ≠ ∅ := fun h0 => h₁ (connected_mono hc (by
      rw [← insert_erase he,h0,union_comm,insert_union,empty_union]))
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
    omega
  obtain ⟨d,hd⟩ := card_eq_one.mp hh
  have hcd : Connected g (insert d (insert e A)) := by
    rw [← insert_erase he,hd,union_comm,insert_union,← insert_empty_eq,insert_union,empty_union] at hc
    simpa [insert_comm d e] using hc
  obtain ⟨w,hw⟩ := free_neighbor hg ha heB hl
  obtain ⟨f,hf,hfu,hfv,hfw,hcf⟩ := avoid_three hg h6 hl ha heB hcd h₁ w
  refine ⟨{f,e},insert_subset hf (singleton_subset_iff.mpr heB),(card_insert_le _ _).trans (by simp),
    by rwa [union_comm,insert_union,← insert_empty_eq,insert_union,empty_union],?_,?_⟩
  · intro v
    by_cases hv : e ∈ star g v
    · have hfv' : f ∉ star g v := by
        rcases (star_iff hl).mp hv with rfl|rfl
        · exact hfu
        exact hfv
      exact (card_le_card (show ({f,e} ∩ star g v) ⊆ {e} by
        intro x hx
        rcases mem_insert.mp (mem_inter.mp hx).1 with rfl|hx'
        · exact (hfv' (mem_inter.mp hx).2).elim
        exact hx')).trans (by simp)
    exact (card_le_card (show ({f,e} ∩ star g v) ⊆ {f} by
      intro x hx
      rcases mem_insert.mp (mem_inter.mp hx).1 with rfl|hxe
      · simp
      rw [mem_singleton.mp hxe] at hx
      exact (hv (mem_inter.mp hx).2).elim)).trans (by simp)
  intro _
  refine ⟨(g e).1,(ends_mem (g := g) (show e ∈ ({f,e} : Finset E) by simp)).1,?_⟩
  intro v hv hne x hx
  by_cases hxe : x = e
  · simp [hxe]
  by_cases hnA : x ∈ A
  · exact Or.inl hnA
  exfalso
  have hwv := hw x (mem_inter.mpr ⟨mem_compl.mpr hnA,(mem_inter.mp hx).2⟩) hxe v hne
    (mem_inter.mp hx).1
  obtain ⟨i,hi⟩ := (vertex_iff hl).mp hv
  rcases mem_insert.mp (mem_inter.mp hi).1 with rfl|hie
  · exact hfw (hwv ▸ (mem_inter.mp hi).2)
  have hev : e ∈ star g v := mem_singleton.mp hie ▸ (mem_inter.mp hi).2
  exact hxe (card_le_one_iff.mp (h6.simple hg hn _ _ hne) hx (mem_inter.mpr ⟨hev,star_left hl e⟩))

#print axioms find_connectors

end
end RailBridge.FactorBridges
