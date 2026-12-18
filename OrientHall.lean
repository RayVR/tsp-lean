import EvenComplements
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Balanced orientations from Hall matchings

Half of each even vertex degree becomes a set of tail slots. Hall's theorem
assigns each edge to one endpoint slot. The resulting orientation has equal
in-degree and out-degree at each vertex.
-/

namespace EvenComplements

open Finset
open DirectedGap

noncomputable section

private theorem spanning_of_balanced_connected {V E : Type} [Fintype E]
    (g : E → V × V) (hflux : ∀ f, flux g (fun _ ↦ 1) f = 0)
    (hcross : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
      ∃ e, f (g e).1 ≠ f (g e).2) :
    Spanning g (fun _ ↦ 1) := by
  refine ⟨hflux, ?_⟩
  intro f hf
  obtain ⟨e, he⟩ := hcross f hf
  let outgoing : ℕ := ∑ e, if f (g e).1 = true ∧ f (g e).2 = false then 1 else 0
  let incoming : ℕ := ∑ e, if f (g e).1 = false ∧ f (g e).2 = true then 1 else 0
  have hdir : outgoing = incoming := by
    have hz := hflux f
    have heq : flux g (fun _ ↦ 1) f = (outgoing : ℤ) - incoming := by
      unfold flux outgoing incoming
      simp only [Nat.cast_one, one_mul]
      push_cast
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro e _
      cases hs : f (g e).1 <;> cases ht : f (g e).2 <;> simp [hs, ht]
    rw [heq] at hz
    omega
  have hvariation : variation g (fun _ ↦ 1) f = outgoing + incoming := by
    unfold variation outgoing incoming
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    cases hs : f (g e).1 <;> cases ht : f (g e).2 <;> simp [hs, ht]
  have hpos : 1 ≤ variation g (fun _ ↦ 1) f := by
    unfold variation
    have hone : (1 : ℕ) = if f (g e).1 ≠ f (g e).2 then 1 else 0 := by simp [he]
    calc
      1 = (if f (g e).1 ≠ f (g e).2 then 1 else 0) := hone
      _ ≤ ∑ q, if f (g q).1 ≠ f (g q).2 then 1 else 0 :=
        single_le_sum (s := univ)
          (f := fun q : E ↦ if f (g q).1 ≠ f (g q).2 then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ e)
  rw [hvariation] at hpos ⊢
  omega

/-- The vertex is one of the two endpoints. -/
def Incident {V E : Type} (ends : E → V × V) (e : E) (v : V) : Prop :=
  v = (ends e).1 ∨ v = (ends e).2

instance incidentDecidable {V E : Type} [DecidableEq V]
    (ends : E → V × V) (e : E) (v : V) : Decidable (Incident ends e v) := by
  unfold Incident
  infer_instance

/-- One tail slot for each unit of half-degree. -/
abbrev TailSlot {V : Type} (k : V → ℕ) := Sigma fun v ↦ Fin (k v)

private theorem incident_vertices_card {V E : Type} [Fintype V] [DecidableEq V]
    (ends : E → V × V) (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (e : E) :
    (univ.filter (Incident ends e)).card = 2 := by
  classical
  have heq : univ.filter (Incident ends e) = {(ends e).1, (ends e).2} := by
    ext v
    simp [Incident, eq_comm]
  rw [heq]
  simp [hloop e]

private theorem endpoint_count {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (A : Finset E) :
    (∑ v, (A.filter fun e ↦ Incident ends e v).card) = 2 * A.card := by
  classical
  calc
    (∑ v, (A.filter fun e ↦ Incident ends e v).card) =
        ∑ v, ∑ e ∈ A, if Incident ends e v then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro v _
      rw [Finset.card_filter]
    _ = ∑ e ∈ A, ∑ v, if Incident ends e v then (1 : ℕ) else 0 := by
      rw [sum_comm]
    _ = ∑ e ∈ A, 2 := by
      apply sum_congr rfl
      intro e _
      rw [← Finset.card_filter]
      exact incident_vertices_card ends hloop e
    _ = 2 * A.card := by simp [mul_comm]

private theorem slot_filter_card {V : Type} [Fintype V] [DecidableEq V]
    (k : V → ℕ) (S : Finset V) :
    (univ.filter fun s : TailSlot k ↦ s.1 ∈ S).card = ∑ v ∈ S, k v := by
  classical
  rw [Finset.card_filter]
  change (∑ s : TailSlot k, if s.1 ∈ S then 1 else 0) = _
  rw [Fintype.sum_sigma]
  simp only [TailSlot]
  calc
    (∑ v, ∑ _i : Fin (k v), if v ∈ S then 1 else 0) =
        ∑ v, if v ∈ S then k v else 0 := by
      apply sum_congr rfl
      intro v _
      split
      · simp_all
      · simp_all
    _ = ∑ v ∈ S, k v := by simp [sum_ite_irrel]

/-- A connected loopless multigraph with even degrees has a spanning orientation. -/
theorem spanning_orientation_of_even_degrees {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
    (ends : E → V × V)
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (heven : ∀ v, Even (univ.filter fun e ↦ Incident ends e v).card)
    (hconnected : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
      ∃ e, f (ends e).1 ≠ f (ends e).2) :
    ∃ orient : E → V × V,
      (∀ e, SameEnds (orient e) (ends e)) ∧ Spanning orient (fun _ ↦ 1) := by
  classical
  choose k hk using heven
  have hdegree (v : V) :
      (univ.filter fun e ↦ Incident ends e v).card = 2 * k v := by
    simpa [two_mul] using hk v
  let related (e : E) (s : TailSlot k) := Incident ends e s.1
  have hhall (A : Finset E) :
      A.card ≤ (univ.filter fun s : TailSlot k ↦ ∃ e ∈ A, related e s).card := by
    let S := univ.filter fun v ↦ ∃ e ∈ A, Incident ends e v
    have hrestrict (v : V) (hv : v ∉ S) :
        (A.filter fun e ↦ Incident ends e v).card = 0 := by
      rw [card_eq_zero]
      apply eq_empty_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨heA, hev⟩ := mem_filter.mp he
      apply hv
      exact mem_filter.mpr ⟨mem_univ _, e, heA, hev⟩
    have hcount :
        2 * A.card = ∑ v ∈ S, (A.filter fun e ↦ Incident ends e v).card := by
      rw [← endpoint_count ends hloop A]
      symm
      rw [sum_subset (subset_univ S)]
      intro v _ hv
      exact hrestrict v hv
    have hlocal (v : V) :
        (A.filter fun e ↦ Incident ends e v).card ≤ 2 * k v := by
      rw [← hdegree v]
      apply card_le_card
      intro e he
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
    have hdouble : 2 * A.card ≤ 2 * ∑ v ∈ S, k v := by
      rw [hcount, Finset.mul_sum]
      exact sum_le_sum fun v _ ↦ hlocal v
    have hcard : A.card ≤ ∑ v ∈ S, k v := by omega
    calc
      A.card ≤ ∑ v ∈ S, k v := hcard
      _ = (univ.filter fun s : TailSlot k ↦ s.1 ∈ S).card :=
        (slot_filter_card k S).symm
      _ = (univ.filter fun s : TailSlot k ↦ ∃ e ∈ A, related e s).card := by
        congr 1
        ext s
        simp only [mem_filter, mem_univ, true_and, S, related]
  obtain ⟨tail, htailInj, htail⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective related).mp hhall
  have htotal : Fintype.card (TailSlot k) = Fintype.card E := by
    rw [Fintype.card_sigma]
    simp only [TailSlot, Fintype.card_fin]
    have hall := endpoint_count ends hloop univ
    have hall' : (∑ v, (univ.filter fun e ↦ Incident ends e v).card) =
        2 * Fintype.card E := by simpa using hall
    have hdegrees : (∑ v, 2 * k v) = 2 * Fintype.card E := by
      rw [← hall']
      apply sum_congr rfl
      intro v _
      exact (hdegree v).symm
    have hmul : (∑ v, 2 * k v) = 2 * ∑ v, k v := by
      rw [Finset.mul_sum]
    rw [hmul] at hdegrees
    omega
  have htailBij : Function.Bijective tail := by
    exact (Fintype.bijective_iff_injective_and_card tail).2 ⟨htailInj, htotal.symm⟩
  let orient (e : E) : V × V :=
    if (tail e).1 = (ends e).1 then ((ends e).1, (ends e).2)
    else ((ends e).2, (ends e).1)
  have horient (e : E) : SameEnds (orient e) (ends e) := by
    unfold orient SameEnds
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsource (e : E) : (orient e).1 = (tail e).1 := by
    have hi := htail e
    unfold related Incident at hi
    unfold orient
    split
    · rename_i h
      exact h.symm
    · rcases hi with h | h
      · contradiction
      · exact h.symm
  have hflux : ∀ f, flux orient (fun _ ↦ 1) f = 0 := by
    intro f
    let q (v : V) : ℤ := if f v = true then 1 else 0
    have htails : (∑ e, q (orient e).1) = ∑ v, k v * q v := by
      calc
        (∑ e, q (orient e).1) = ∑ e, q (tail e).1 := by
          apply sum_congr rfl
          intro e _
          rw [hsource]
        _ = ∑ s : TailSlot k, q s.1 :=
          Fintype.sum_bijective tail htailBij _ _ fun _ ↦ rfl
        _ = ∑ v, ∑ _i : Fin (k v), q v := Fintype.sum_sigma _
        _ = ∑ v, k v * q v := by simp [nsmul_eq_mul]
    have hincidence :
        (∑ e, (q (ends e).1 + q (ends e).2)) = ∑ v, (2 * k v) * q v := by
      calc
        (∑ e, (q (ends e).1 + q (ends e).2)) =
            ∑ v, ∑ e ∈ univ.filter (fun e ↦ Incident ends e v), q v := by
          simp_rw [sum_filter]
          rw [sum_comm]
          apply sum_congr rfl
          intro e _
          rw [← sum_filter]
          have heq : univ.filter (Incident ends e) = {(ends e).1, (ends e).2} := by
            ext v
            simp [Incident, eq_comm]
          rw [heq]
          simp [hloop e]
        _ = ∑ v, (2 * k v) * q v := by
          apply sum_congr rfl
          intro v _
          rw [sum_const, nsmul_eq_mul, hdegree]
          push_cast
          ring
    have htargets : (∑ e, q (orient e).2) = ∑ v, k v * q v := by
      have hendsum : ∀ e, q (orient e).1 + q (orient e).2 =
          q (ends e).1 + q (ends e).2 := by
        intro e
        rcases horient e with h | h
        · rw [h]
        · rw [h]
          simp [add_comm]
      have htotalOrient :
          (∑ e, (q (orient e).1 + q (orient e).2)) = ∑ v, (2 * k v) * q v := by
        rw [show (∑ e, (q (orient e).1 + q (orient e).2)) =
          ∑ e, (q (ends e).1 + q (ends e).2) by
            apply sum_congr rfl
            intro e _
            exact hendsum e]
        exact hincidence
      rw [sum_add_distrib, htails] at htotalOrient
      have hsplit : (∑ v, (2 * k v) * q v) =
          (∑ v, k v * q v) + ∑ v, k v * q v := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro v _
        ring
      rw [hsplit] at htotalOrient
      omega
    unfold flux
    simp only [Nat.cast_one, one_mul]
    change (∑ e, (q (orient e).1 - q (orient e).2)) = 0
    rw [sum_sub_distrib, htails, htargets, sub_self]
  refine ⟨orient, horient, ?_⟩
  apply spanning_of_balanced_connected orient hflux
  intro f hf
  obtain ⟨e, he⟩ := hconnected f hf
  refine ⟨e, ?_⟩
  rcases horient e with h | h
  · simpa [h] using he
  · rw [h]
    simpa using he.symm

/-- Even connected complements imply the fixed `4/3` tour-hull bound. -/
theorem even_complements_of_even_degrees {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (hn : 3 ≤ Fintype.card V)
    (ends : E → V × V) (color : E → Fin 3)
    (hne : ∀ i, Nonempty (Complement color i))
    (hloop : ∀ i (e : Complement color i), (ends e.1).1 ≠ (ends e.1).2)
    (heven : ∀ i v, Even
      (univ.filter fun e : Complement color i ↦
        Incident (fun q : Complement color i ↦ ends q.1) e v).card)
    (hconnected : ∀ i (f : V → Bool), (∃ u v, f u ≠ f v) →
      ∃ e : Complement color i, f (ends e.1).1 ≠ f (ends e.1).2)
    (x : V → V → ℝ)
    (hdouble : ∀ a b, ∑ e, FractionalCuts.edgeInd
      (ends e).1 (ends e).2 a b = 2 * x a b) :
    ∃ r z, z ∈ convexHull ℝ (TourHull.points r) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
        (∀ u v w, c u w ≤ c u v + c v w) →
        FractionalCuts.objective c z ≤
          (4 / 3 : ℝ) * FractionalCuts.objective c x := by
  have hconstruct : ∀ i, ∃ orient : Complement color i → V × V,
      (∀ e, SameEnds (orient e) (ends e.1)) ∧ Spanning orient (fun _ ↦ 1) := by
    intro i
    letI : Nonempty (Complement color i) := hne i
    exact spanning_orientation_of_even_degrees
      (fun e : Complement color i ↦ ends e.1) (hloop i) (heven i) (hconnected i)
  choose orient horient hspan using hconstruct
  exact even_complements hn ends color orient hne horient hspan x hdouble

#print axioms spanning_orientation_of_even_degrees
#print axioms even_complements_of_even_degrees

end
end EvenComplements
