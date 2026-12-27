import FactorContacts.Rebates

/-!
# Pairs whose component misses every large part

Each such pair uses two edges at a vertex.
Each contact excludes one color. An edge to a vertex with at least two
contacts occurs in at most one of these pairs.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {B : Finset V}
    {i : Duo}

def missed (g : E → V × V) (D : Finset E) (k : E → Fin 4) (L : Finset V) (v : V) :=
  univ.filter fun j : Duo => Disjoint (labels g D k j v) L

def occurrences (I : Finset Duo) (a : Fin 4) := I.filter fun i => a ∈ i.val

omit [Fintype V] in
theorem occurrences_sum (hp : Proper g k) (I : Finset Duo) (v : V) :
    ∑ e ∈ star g v, (occurrences I (k e)).card = 2 * I.card := by
  have he (j : Duo) : ((star g v).filter fun e => k e ∈ j.val).card = 2 := by
    have hh : (((star g v).filter fun e => k e ∈ j.val).image k) = j.val := by
      ext a
      constructor
      · intro h
        obtain ⟨e,he,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp he).2
      intro h
      obtain ⟨m,_,hm,hk⟩ := hp v
      have hs : m a ∈ star g v := hm ▸ mem_image_of_mem m (mem_univ a)
      exact mem_image.mpr ⟨m a,mem_filter.mpr ⟨hs,by rwa [hk]⟩,hk a⟩
    rw [← card_image_iff.mpr ((colors_inj hp v).mono
      (show (↑((star g v).filter fun e => k e ∈ j.val) : Set E) ⊆ ↑(star g v)
        from fun _ h => (mem_filter.mp h).1)),hh,duo_size]
  unfold occurrences
  simp only [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter,he]
  rw [sum_const,smul_eq_mul,mul_comm]

theorem missed_avoids (hv : v ∉ L) (hi : i ∈ missed g D k L v) :
    Disjoint i.val (contact g L k v) := by
  refine disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨e,he,rfl⟩ := mem_image.mp hb
  have hm : tip g v e ∈ labels g D k i v := by
    rw [← label_tip (mem_inter.mp he).2 ha]
    exact mem_cell _ _ _
  exact disjoint_left.mp (mem_filter.mp hi).2 hm (tip_large hv he)

theorem missed_le (hp : Proper g k) (hv : v ∉ L) :
    (missed g D k L v).card ≤ (4 - (portsTo g L v).card).choose 2 := by
  rw [← contact_size hp,← omit_colors]
  exact card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,missed_avoids hv h⟩

theorem missed_tip (he : e ∈ star g v) (hi : i ∈ occurrences (missed g D k L v) (k e)) :
    i ∈ missed g D k L (tip g v e) := by
  obtain ⟨hm,ha⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,by rw [label_tip he ha]; exact (mem_filter.mp hm).2⟩

theorem missed_near (hg : Quartic g) (hp : Proper g k) (hv : v ∈ near g L 2) :
    (missed g D k L v).card ≤ 1 := by
  obtain ⟨hn,ht⟩ := in_near.mp hv
  apply (missed_le hp hn).trans
  have hu := ports_le hg L v
  interval_cases (portsTo g L v).card <;> decide

theorem edge_misses (hp : Proper g k) (hv : v ∉ L) (hn : e ∉ portsTo g L v)
    (he : e ∈ star g v) :
    (occurrences (missed g D k L v) (k e)).card ≤ 3 - (portsTo g L v).card := by
  have hn' := not_contact hp he (L := L) (fun h => hn (mem_inter.mpr ⟨h,he⟩))
  have hc : ((insert (k e) (contact g L k v))ᶜ).card = 3 - (portsTo g L v).card := by
    rw [card_compl,card_insert_of_not_mem hn',contact_size hp,Fintype.card_fin]
    omega
  rw [← hc]
  refine card_le_card_of_injOn (partner (k e)) ?_ (partner_inj _ _)
  intro j hj
  obtain ⟨hm,ha⟩ := mem_filter.mp hj
  obtain ⟨hb,hne⟩ := partner_mem ha
  exact mem_compl.mpr fun h => (mem_insert.mp h).elim hne.symm
    (disjoint_left.mp (missed_avoids hv hm) hb)

theorem port_misses (hv : v ∉ L) (he : e ∈ portsTo g L v) :
    (occurrences (missed g D k L v) (k e)).card = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_not_mem]
  intro j hj
  obtain ⟨hm,ha⟩ := mem_filter.mp hj
  exact disjoint_left.mp (missed_avoids hv hm) ha (mem_image_of_mem k he)

theorem edge_overlap (hp : Proper g k) (hv : v ∉ L)
    (hc : (portsTo g L v).card = 1) (he : e ∈ star g v) (hn : tip g v e ∈ near g L 2)
    (hi : i ∈ occurrences (missed g D k L v) (k e)) :
    0 < (contact g L k v ∩ contact g L k (tip g v e)).card := by
  have hv' := missed_avoids hv (mem_filter.mp hi).1
  have hw' := missed_avoids (in_near.mp hn).1 (missed_tip he hi)
  have hsub : contact g L k v ∪ contact g L k (tip g v e) ⊆ i.valᶜ := by
    intro b hb
    exact mem_compl.mpr fun h => (mem_union.mp hb).elim
      (disjoint_left.mp hv' h) (disjoint_left.mp hw' h)
  have h := card_le_card hsub
  rw [card_compl,Fintype.card_fin,duo_size] at h
  have hu := card_union_add_card_inter (contact g L k v) (contact g L k (tip g v e))
  rw [contact_size hp,contact_size hp] at hu
  have := (in_near.mp hn).2
  omega

end
end RailBridge.FactorSwap
