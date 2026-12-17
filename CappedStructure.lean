import CappedRails
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
The capped rail graph has degree at most three.
It stays connected after the removal of one city.
-/

namespace CappedRails

open Finset SimpleGraph

noncomputable section

local instance (h : ℕ) : DecidableRel (graph h).Adj := Classical.decRel _

private theorem endpoint_neighbor_unique {h : ℕ} {v w z : City h}
    (hv : v.2.val = 0 ∨ v.2.val = h)
    (hw : (graph h).Adj v w) (hz : (graph h).Adj v z)
    (hlane : w.1 = z.1) : w = z := by
  apply Prod.ext hlane
  apply Fin.ext
  rw [adj_iff] at hw hz
  rcases hw with ⟨hvw,hdw⟩ | ⟨hvw,hpw,hew⟩ <;>
    rcases hz with ⟨hvz,hdz⟩ | ⟨hvz,hpz,hez⟩
  · simp [Nat.dist] at hdw hdz
    omega
  · exfalso
    exact hvz (hvw.trans hlane)
  · exfalso
    exact hvw (hvz.trans hlane.symm)
  · omega

/-- Each endpoint has degree three. -/
theorem degree_endpoint {h : ℕ} (hh : 3 ≤ h) (v : City h)
    (hv : v.2.val = 0 ∨ v.2.val = h) : (graph h).degree v = 3 := by
  rw [← card_neighborFinset_eq_degree]
  calc
    #((graph h).neighborFinset v) = #(univ : Finset (Fin 3)) := by
      apply Finset.card_bij (fun w _ => w.1)
      · simp
      · intro w hw z hz heq
        exact endpoint_neighbor_unique hv
          ((mem_neighborFinset _ _ _).mp hw) ((mem_neighborFinset _ _ _).mp hz) heq
      · intro j hj
        rcases hv with hv0 | hvh
        · by_cases hji : j = v.1
          · let w : City h := (j,⟨1,by omega⟩)
            refine ⟨w,?_,?_⟩
            · rw [mem_neighborFinset,adj_iff]
              left
              refine ⟨hji.symm,?_⟩
              simp [w,hv0,Nat.dist]
            · simp [w]
          · let w : City h := (j,⟨0,by omega⟩)
            refine ⟨w,?_,?_⟩
            · rw [mem_neighborFinset,adj_iff]
              right
              exact ⟨Ne.symm hji,by simp [w,hv0],Or.inl hv0⟩
            · simp [w]
        · by_cases hji : j = v.1
          · let w : City h := (j,⟨h - 1,by omega⟩)
            refine ⟨w,?_,?_⟩
            · rw [mem_neighborFinset,adj_iff]
              left
              refine ⟨hji.symm,?_⟩
              simp [w,hvh,Nat.dist]
              omega
            · simp [w]
          · let w : City h := (j,⟨h,by omega⟩)
            refine ⟨w,?_,?_⟩
            · rw [mem_neighborFinset,adj_iff]
              right
              exact ⟨Ne.symm hji,by simp [w,hvh],Or.inr hvh⟩
            · simp [w]
    _ = 3 := by simp

/-- Each internal city has degree two. -/
theorem degree_internal {h : ℕ} (v : City h)
    (hzero : 0 < v.2.val) (htop : v.2.val < h) : (graph h).degree v = 2 := by
  rw [← card_neighborFinset_eq_degree]
  calc
    #((graph h).neighborFinset v) = #(univ : Finset Bool) := by
      apply Finset.card_bij
        (fun w _ => decide (w.2.val < v.2.val))
      · intro w hw
        exact mem_univ _
      · intro w hw z hz heq
        have haw := (adj_iff h).mp ((mem_neighborFinset _ _ _).mp hw)
        have haz := (adj_iff h).mp ((mem_neighborFinset _ _ _).mp hz)
        rcases haw with ⟨hvw,hdw⟩ | ⟨_,_,he⟩
        · rcases haz with ⟨hvz,hdz⟩ | ⟨_,_,he⟩
          · apply Prod.ext (hvw.symm.trans hvz)
            apply Fin.ext
            by_cases hbelow : w.2.val < v.2.val
            · have hzbelow : z.2.val < v.2.val := by
                simpa [hbelow] using heq
              simp [Nat.dist] at hdw hdz
              omega
            · have hzbelow : ¬z.2.val < v.2.val := by
                simpa [hbelow] using heq
              simp [Nat.dist] at hdw hdz
              omega
          · omega
        · omega
      · intro b hb
        cases b with
        | false =>
            let w : City h := (v.1,⟨v.2.val + 1,by omega⟩)
            refine ⟨w,?_,?_⟩
            · rw [mem_neighborFinset,adj_iff]
              left
              simp [w,Nat.dist]
            · simp [w]
        | true =>
            let w : City h := (v.1,⟨v.2.val - 1,by omega⟩)
            refine ⟨w,?_,?_⟩
            · rw [mem_neighborFinset,adj_iff]
              left
              refine ⟨rfl,?_⟩
              simp [w,Nat.dist]
              omega
            · simp [w]
              exact_mod_cast hzero
    _ = 2 := by simp

/-- Each city has degree at most three. -/
theorem degree_le_three {h : ℕ} (hh : 3 ≤ h) (v : City h) :
    (graph h).degree v ≤ 3 := by
  by_cases hzero : v.2.val = 0
  · rw [degree_endpoint hh v (Or.inl hzero)]
  by_cases htop : v.2.val = h
  · rw [degree_endpoint hh v (Or.inr htop)]
  rw [degree_internal v (by omega) (by omega)]
  omega

private theorem induced_adj {h : ℕ} {x u v : City h}
    (hu : u ≠ x) (hv : v ≠ x) (hadj : (graph h).Adj u v) :
    ((graph h).induce {z | z ≠ x}).Adj ⟨u,hu⟩ ⟨v,hv⟩ :=
  hadj

private theorem reachable_zero {h : ℕ} (x : City h) (i : Fin 3)
    (p : Fin (h + 1))
    (safe : ∀ q : Fin (h + 1), q.val ≤ p.val → (i,q) ≠ x) :
    ((graph h).induce {z | z ≠ x}).Reachable
      ⟨(i,p),safe p le_rfl⟩
      ⟨(i,⟨0,by omega⟩),safe ⟨0,by omega⟩ (Nat.zero_le _)⟩ := by
  by_cases hp0 : p.val = 0
  · have heq :
        (⟨(i,p),safe p le_rfl⟩ : {z : City h // z ≠ x}) =
          ⟨(i,⟨0,by omega⟩),safe ⟨0,by omega⟩ (Nat.zero_le _)⟩ := by
      apply Subtype.ext
      change (i,p) = (i,⟨0,by omega⟩)
      exact Prod.ext rfl (Fin.ext hp0)
    rw [heq]
  · let q : Fin (h + 1) := ⟨p.val - 1,by omega⟩
    have hqle : q.val ≤ p.val := by simp [q]
    have hqavoid : (i,q) ≠ x := safe q hqle
    have hadj : (graph h).Adj (i,p) (i,q) := by
      rw [adj_iff]
      left
      refine ⟨rfl,?_⟩
      simp [q,Nat.dist]
      omega
    have hstep := induced_adj (safe p le_rfl) hqavoid hadj
    have htail := reachable_zero x i q
      (fun r hr => safe r (hr.trans hqle))
    exact hstep.reachable.trans htail
termination_by p.val
decreasing_by
  change p.val - 1 < p.val
  exact Nat.sub_lt (Nat.zero_lt_of_ne_zero hp0) (by omega)

private theorem reachable_top {h : ℕ} (x : City h) (i : Fin 3)
    (p : Fin (h + 1))
    (safe : ∀ q : Fin (h + 1), p.val ≤ q.val → (i,q) ≠ x) :
    ((graph h).induce {z | z ≠ x}).Reachable
      ⟨(i,p),safe p le_rfl⟩
      ⟨(i,⟨h,Nat.lt_succ_self h⟩),safe ⟨h,Nat.lt_succ_self h⟩
        (Nat.le_of_lt_succ p.isLt)⟩ := by
  by_cases hph : p.val = h
  · have heq :
        (⟨(i,p),safe p le_rfl⟩ : {z : City h // z ≠ x}) =
          ⟨(i,⟨h,Nat.lt_succ_self h⟩),safe ⟨h,Nat.lt_succ_self h⟩
            (Nat.le_of_lt_succ p.isLt)⟩ := by
      apply Subtype.ext
      change (i,p) = (i,⟨h,Nat.lt_succ_self h⟩)
      exact Prod.ext rfl (Fin.ext hph)
    rw [heq]
  · let q : Fin (h + 1) := ⟨p.val + 1,by omega⟩
    have hpq : p.val ≤ q.val := by simp [q]
    have hqavoid : (i,q) ≠ x := safe q hpq
    have hadj : (graph h).Adj (i,p) (i,q) := by
      rw [adj_iff]
      left
      simp [q,Nat.dist]
    have hstep := induced_adj (safe p le_rfl) hqavoid hadj
    have htail := reachable_top x i q
      (fun r hr => safe r (hpq.trans hr))
    exact hstep.reachable.trans htail
termination_by h - p.val
decreasing_by simp [q]; omega

private def safeLane (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

private theorem safeLane_ne (i : Fin 3) : safeLane i ≠ i := by
  fin_cases i <;> decide

private theorem cap_adj {h : ℕ} {i j : Fin 3} {p : Fin (h + 1)}
    (hij : i ≠ j) (hp : p.val = 0 ∨ p.val = h) :
    (graph h).Adj (i,p) (j,p) := by
  rw [adj_iff]
  exact Or.inr ⟨hij,rfl,hp⟩

/-- The graph stays connected after the removal of one city. -/
theorem connected_delete {h : ℕ} (_hh : 3 ≤ h) (x : City h) :
    ((graph h).induce {v | v ≠ x}).Connected := by
  let k := safeLane x.1
  have hk : k ≠ x.1 := safeLane_ne x.1
  have hanchor : (k,⟨0,by omega⟩) ≠ x := by
    intro heq
    exact hk (congrArg Prod.fst heq)
  let anchor : {v : City h // v ≠ x} := ⟨(k,⟨0,by omega⟩),hanchor⟩
  have reach_anchor : ∀ u : {v : City h // v ≠ x},
      ((graph h).induce {v | v ≠ x}).Reachable u anchor := by
    rintro ⟨⟨i,p⟩,hu⟩
    by_cases hix : i = x.1
    · have hposne : p.val ≠ x.2.val := by
        intro heq
        apply hu
        exact Prod.ext hix (Fin.ext heq)
      by_cases hbelow : p.val < x.2.val
      · have hsafe (q : Fin (h + 1)) (hq : q.val ≤ p.val) : (i,q) ≠ x := by
          intro heq
          have hqpos : q.val = x.2.val :=
            congrArg (fun z : City h => z.2.val) heq
          omega
        have hdown := reachable_zero x i p hsafe
        have hi0 : (i,⟨0,by omega⟩) ≠ x := hsafe ⟨0,by omega⟩ (Nat.zero_le _)
        have hcapOld : (graph h).Adj (i,⟨0,by omega⟩) (k,⟨0,by omega⟩) :=
          cap_adj (hix.trans_ne hk.symm) (Or.inl rfl)
        have hcap := induced_adj hi0 hanchor hcapOld
        exact hdown.trans hcap.reachable
      · have habove : x.2.val < p.val := by omega
        have hsafe (q : Fin (h + 1)) (hq : p.val ≤ q.val) : (i,q) ≠ x := by
          intro heq
          have hqpos : q.val = x.2.val :=
            congrArg (fun z : City h => z.2.val) heq
          omega
        have hup := reachable_top x i p hsafe
        have hih : (i,⟨h,by omega⟩) ≠ x :=
          hsafe ⟨h,by omega⟩ (Nat.le_of_lt_succ p.isLt)
        have hkh : (k,⟨h,by omega⟩) ≠ x := by
          intro heq
          exact hk (congrArg Prod.fst heq)
        have hcapOld : (graph h).Adj (i,⟨h,by omega⟩) (k,⟨h,by omega⟩) :=
          cap_adj (hix.trans_ne hk.symm) (Or.inr rfl)
        have hcap := induced_adj hih hkh hcapOld
        have hsafeK (q : Fin (h + 1)) (_hq : q.val ≤ h) : (k,q) ≠ x := by
          intro heq
          exact hk (congrArg Prod.fst heq)
        have hdown := reachable_zero x k ⟨h,by omega⟩ hsafeK
        exact hup.trans (hcap.reachable.trans hdown)
    · have hsafe (q : Fin (h + 1)) (_hq : q.val ≤ p.val) : (i,q) ≠ x := by
        intro heq
        exact hix (congrArg Prod.fst heq)
      have hdown := reachable_zero x i p hsafe
      by_cases hik : i = k
      · simpa [anchor,hik] using hdown
      · have hi0 : (i,⟨0,by omega⟩) ≠ x := hsafe ⟨0,by omega⟩ (Nat.zero_le _)
        have hcapOld : (graph h).Adj (i,⟨0,by omega⟩) (k,⟨0,by omega⟩) :=
          cap_adj hik (Or.inl rfl)
        have hcap := induced_adj hi0 hanchor hcapOld
        exact hdown.trans hcap.reachable
  exact @SimpleGraph.Connected.mk _ _
    (fun u v => (reach_anchor u).trans (reach_anchor v).symm) ⟨anchor⟩

#print axioms degree_endpoint
#print axioms degree_internal
#print axioms degree_le_three
#print axioms connected_delete

end

end CappedRails
