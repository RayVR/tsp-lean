import FactorSwaps.Families

/-!
# All components that contain large free parts

The index consists of a color pair and a component that meets the
union of large parts. The trace of the component on that union keeps
the two ends beyond each pair of ports.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

def hits (g : E → V × V) (D X : Finset E) : Finset (Finset V) :=
  (clusters g (X ∪ D) univ).parts.filter fun A => (A ∩ large g D).Nonempty

abbrev Sections (g : E → V × V) (D : Finset E) (k : E → Fin 4) :=
  Σ i : Duo, ↥(hits g D (factor k i))

def traceSet (g : E → V × V) (D : Finset E) (k : E → Fin 4)
    (t : Sections g D k) : Finset V := t.2.val ∩ large g D

private theorem one_hit (hv : v ∈ large g D) (X : Finset E) :
    (∑ A : ↥(hits g D X), if v ∈ A.val ∩ large g D then 1 else 0 : ℕ) = 1 := by
  let B := cell g (X ∪ D) v
  have hB : v ∈ B ∩ large g D := mem_inter.mpr ⟨mem_cell _ _ _,hv⟩
  have hmem : B ∈ hits g D X := mem_filter.mpr ⟨cell_mem _ _ _,⟨v,hB⟩⟩
  rw [← card_filter,card_eq_one]
  refine ⟨⟨B,hmem⟩,?_⟩
  ext A
  simp only [mem_filter,mem_singleton,mem_univ,true_and]
  constructor
  · intro h
    exact Subtype.ext ((clusters g (X ∪ D) univ).part_eq_of_mem
      (mem_filter.mp A.property).1 (mem_inter.mp h).1).symm
  rintro rfl
  exact hB

private theorem trace_multiplicity (hv : v ∈ large g D) (k : E → Fin 4) :
    multiplicity (traceSet g D k) v = 6 := by
  rw [multiplicity,card_filter,Fintype.sum_sigma]
  change (∑ i : Duo, ∑ A : ↥(hits g D (factor k i)), if v ∈ A.val ∩ large g D then 1 else 0) = 6
  simp_rw [one_hit hv]
  rw [sum_const,smul_eq_mul,card_univ,duo_card,mul_one]

private theorem hit_sep (hu : u ∈ large g D) (hv : v ∈ large g D) (X : Finset E) :
    ∑ A : ↥(hits g D X), jump (decide (u ∈ A.val ∩ large g D))
        (decide (v ∈ A.val ∩ large g D)) ≤ 2 := by
  refine le_trans ?_ (congrArg₂ (· + ·) (one_hit hu X) (one_hit hv X)).le
  rw [← sum_add_distrib]
  refine sum_le_sum fun A _ => ?_
  by_cases h : u ∈ A.val <;> by_cases h' : v ∈ A.val <;> simp [jump,hu,hv,h,h']

private theorem trace_separations (k : E → Fin 4) {e : E} (he : e ∈ inside g (large g D)) :
    separations (traceSet g D k) (g e).1 (g e).2 ≤ 6 := by
  obtain ⟨hu,hv⟩ := mem_inside.mp he
  rw [separations,Fintype.sum_sigma]
  have hc : (∑ i : Duo, if k e ∉ i.val then 2 else 0 : ℕ) = 6 := by
    rw [← sum_filter,sum_const,smul_eq_mul,omit_one]
  refine le_trans (sum_le_sum fun i _ => ?_) hc.le
  by_cases h : k e ∈ i.val
  · rw [if_neg (not_not.mpr h)]
    apply le_of_eq
    refine sum_eq_zero fun A _ => ?_
    have ha := part_closed (mem_filter.mp A.property).1 e
      (mem_union_left _ (mem_factor.mpr h))
    change jump (decide (_ ∈ A.val ∩ large g D)) (decide (_ ∈ A.val ∩ large g D)) = 0
    simp [jump,hu,hv,ha]
  rw [if_pos h]
  exact hit_sep hu hv _

private theorem trace_pair (hp : Proper g k) (hv : v ∉ large g D)
    {a b : E} (ha : a ∈ portsTo g (large g D) v) (hb : b ∈ portsTo g (large g D) v)
    (hne : a ≠ b) :
    ∃ t : Sections g D k, (k a ∈ t.1.val ∧ k b ∈ t.1.val) ∧
      tip g v a ∈ traceSet g D k t ∧ tip g v b ∈ traceSet g D k t := by
  have h : k a ≠ k b := fun h => hne (ports_inj hp _ _ ha hb h)
  let i := duo (k a) (k b) h
  let A := cell g (factor k i ∪ D) v
  have ht (e : E) (he : e ∈ portsTo g (large g D) v) (hi : k e ∈ i.val) :
      tip g v e ∈ A ∩ large g D := by
    obtain ⟨hc,hs⟩ := mem_inter.mp he
    exact mem_inter.mpr ⟨((cell_closed g (factor k i ∪ D) v).tip_iff hs
      (mem_union_left _ (mem_factor.mpr hi))).mp (mem_cell _ _ _),(tip_in hv hs).mp hc⟩
  have hi : k a ∈ i.val ∧ k b ∈ i.val := by simp [i,duo]
  have h₁ := ht _ ha hi.1
  have hA : A ∈ hits g D (factor k i) :=
    mem_filter.mpr ⟨cell_mem _ _ _,⟨_,h₁⟩⟩
  exact ⟨⟨i,⟨A,hA⟩⟩,hi,h₁,ht _ hb hi.2⟩

theorem hits_bound (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : Ten.CutBound g) (hp : Proper g k) (D : Finset E) :
    10 * (∑ i : Duo, (hits g D (factor k i)).card) ≤
      60 + 3 * (∑ A ∈ (clusters g D univ).parts.filter fun B => 4 ≤ B.card, (border g A).card)
        + ∑ v ∈ (large g D)ᶜ, extra (portsTo g (large g D) v).card := by
  have hclosed (t : Sections g D k) : Closed g D (traceSet g D k t) :=
    ((part_closed (mem_filter.mp t.2.property).1).restrict subset_union_right).inter
      (large_closed g D)
  have h := family_charge (D := D) (F := traceSet g D k) (d := Sigma.fst) hg hl hw hp
    (fun _ => inter_subset_right) hclosed (fun t => (mem_filter.mp t.2.property).2)
    (fun _ hv => trace_multiplicity hv k) (fun _ he => trace_separations k he)
    (fun _ hv _ ha _ hb hne => trace_pair hp hv ha hb hne)
  simpa only [Sections,Fintype.card_sigma,Fintype.card_coe,large_parts] using h

#print axioms hits_bound

end
end RailBridge.FactorSwap
