import CombGap
import CutObjectives
import LiftedSubtour
import PairCycle
import TourMoments

namespace PrismAttainment
open Finset FractionalCuts SelectedCutTours TSPRealTours
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Assign alternating orientations to a list of columns. -/
def alternatePairs {I : Type*} : Bool → List I → List (I × Bool)
  | _, [] => []
  | b, i :: rest => (i,b) :: alternatePairs (!b) rest

@[simp] theorem map_fst_alternatePairs {I : Type*} (b : Bool) (cols : List I) :
    (alternatePairs b cols).map Prod.fst = cols := by
  induction cols generalizing b with
  | nil => rfl
  | cons i rest ih => simp [alternatePairs,ih]

private theorem tailCost_alternate {I : Type*} [DecidableEq I]
    (u : I) (b : Bool) (cols : List I) (hcols : (u :: cols).Nodup) :
    PairCycle.tailCostPairs CombGap.cost u b (alternatePairs (!b) cols) =
      4 * (cols.length : ℝ) := by
  induction cols generalizing u b with
  | nil => simp [alternatePairs,PairCycle.tailCostPairs]
  | cons v rest ih =>
      have huv : u ≠ v := by
        intro huv
        exact (List.nodup_cons.mp hcols).1 (by simp [huv])
      have htail : (v :: rest).Nodup := (List.nodup_cons.mp hcols).2
      simp only [alternatePairs,PairCycle.tailCostPairs,List.length_cons,Nat.cast_add,
        Nat.cast_one]
      rw [ih v (!b) htail]
      cases b <;> simp [CombGap.cost,huv]
      <;> ring

private theorem lastPair_even {I : Type*} (u : I) (b : Bool) (cols : List I)
    (heven : Even cols.length) :
    (PairCycle.lastPair u b (alternatePairs (!b) cols)).2 = b := by
  cases cols with
  | nil => rfl
  | cons v rest =>
      cases rest with
      | nil => simp at heven
      | cons w tail =>
          have htail : Even tail.length := by
            rcases heven with ⟨k,hk⟩
            refine ⟨k - 1,?_⟩
            simp only [List.length_cons] at hk ⊢
            omega
          simp only [alternatePairs,PairCycle.lastPair,Bool.not_not]
          exact lastPair_even w b tail htail
termination_by cols.length

private theorem lastPair_fst_mem {I : Type*} (u : I) (b : Bool) (cols : List I)
    (hne : cols ≠ []) :
    (PairCycle.lastPair u b (alternatePairs (!b) cols)).1 ∈ cols := by
  cases cols with
  | nil => exact (hne rfl).elim
  | cons v rest =>
      cases rest with
      | nil => simp [alternatePairs,PairCycle.lastPair]
      | cons w tail =>
          simp only [alternatePairs,PairCycle.lastPair]
          exact List.mem_cons_of_mem v
            (lastPair_fst_mem v (!b) (w :: tail) (by simp))
termination_by cols.length

/-- Alternation attains the odd-prism bound for each order of the columns. -/
theorem cycleCost_alternate {I : Type*} [DecidableEq I]
    (u : I) (cols : List I) (hcols : (u :: cols).Nodup)
    (hne : cols ≠ []) (heven : Even cols.length) :
    PairCycle.cycleCostPairs CombGap.cost u false (alternatePairs true cols) =
      4 * ((cols.length + 1 : ℕ) : ℝ) + 1 := by
  have hlastRow := lastPair_even u false cols heven
  have hlastMem := lastPair_fst_mem u false cols hne
  have hlastCol : (PairCycle.lastPair u false (alternatePairs true cols)).1 ≠ u :=
    fun h => (List.nodup_cons.mp hcols).1 (h ▸ hlastMem)
  change CombGap.cost (u,false) (u,true) +
      PairCycle.tailCostPairs CombGap.cost u false (alternatePairs true cols) +
      CombGap.cost
        ((PairCycle.lastPair u false (alternatePairs true cols)).1,
          !(PairCycle.lastPair u false (alternatePairs true cols)).2) (u,false) = _
  have htail := tailCost_alternate u false cols hcols
  simp only [Bool.not_false] at htail hlastRow hlastMem
  rw [htail]
  simp only [CombGap.cost]
  rw [hlastRow]
  simp [hlastCol]
  ring

/-- An odd prism has a tour that attains the comb lower bound. -/
theorem exists_tour_at_bound {I : Type*} [Fintype I] [DecidableEq I]
    (hodd : Odd (Fintype.card I)) (hcard : 3 ≤ Fintype.card I) :
    ∃ (r : I × Bool) (l : List (I × Bool)), IsTour r l ∧
      pathCost CombGap.cost r l r = 4 * (Fintype.card I : ℝ) + 1 := by
  let cols : List I := Finset.univ.toList
  have hlen : cols.length = Fintype.card I := by simp [cols]
  have hcols : cols.Nodup := by
    exact Finset.nodup_toList univ
  have hcover : ∀ i : I, i ∈ cols := by simp [cols]
  cases hlist : cols with
  | nil => simp [hlist] at hlen; omega
  | cons u rest =>
      have hord : PairCycle.IsColumnOrder (u :: rest) :=
        ⟨by simp,by simpa [hlist] using hcols,by simpa [hlist] using hcover⟩
      have hrest : rest ≠ [] := by
        intro hr
        simp [hlist,hr] at hlen
        omega
      have heven : Even rest.length := by
        rcases hodd with ⟨k,hk⟩
        refine ⟨k,?_⟩
        simp only [hlist,List.length_cons] at hlen
        omega
      let ps := alternatePairs true rest
      refine ⟨(u,false),(u,true) :: PairCycle.orientedVerticesOfPairs ps,?_,?_⟩
      · apply PairCycle.isTour_of_pairs u false ps
        simpa [ps,map_fst_alternatePairs] using hord
      · change pathCost CombGap.cost (u,false)
          ((u,true) :: PairCycle.orientedVerticesOfPairs (alternatePairs true rest))
          (u,false) = _
        have hpair := PairCycle.pathCost_pairCycle CombGap.cost u false
          (alternatePairs true rest)
        simp only [Bool.not_false] at hpair
        rw [hpair]
        rw [cycleCost_alternate u rest hord.2.1 hrest heven]
        simp only [hlist,List.length_cons] at hlen
        norm_num at hlen ⊢
        rw [← hlen]
        norm_num

/-- Each signed level attains the odd-prism tour value. -/
theorem signed_objective_at_bound {I : Type*} [Fintype I] [DecidableEq I]
    (hodd : Odd (Fintype.card I)) (hcard : 3 ≤ Fintype.card I) (d : ℕ) :
    ∃ m : Finset ((I × Bool) × (I × Bool)) → ℝ,
      LiftedSubtour.Signed d m ∧
      objective CombGap.cost (fun u v => m {(u,v)}) =
        4 * (Fintype.card I : ℝ) + 1 := by
  obtain ⟨r,l,ht,hcost⟩ := exists_tour_at_bound hodd hcard
  have hvertex : 3 ≤ Fintype.card (I × Bool) := by
    simp only [Fintype.card_prod,Fintype.card_bool]
    omega
  obtain ⟨x,h01,hsigned,_,hobjective⟩ :=
    TourMoments.exists_signed_tour_point hvertex ht
  refine ⟨TourMoments.moment x,hsigned d,?_⟩
  have hsingle (u v : I × Bool) : TourMoments.moment x {(u,v)} = x u v := by
    simpa using TourMoments.moment_insert_one h01 (∅ : Finset ((I × Bool) × (I × Bool))) u v
  simp_rw [hsingle]
  exact (hobjective CombGap.cost CombGap.symm).trans hcost

#print axioms exists_tour_at_bound
#print axioms signed_objective_at_bound
end
end PrismAttainment
