import RailFold.Prices
import RailFold.Loads
import RailFold.Contacts
import LegCuts

/-!
# Certificates on a fixed city set

The metric can change. At an LP optimum the value cannot change.
Each integer list of walks retains its length, even if a row omits a path step.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open FractionalCuts PairMeanCost Subdivision TSPRealTours
variable {V : Type} [Fintype V] [DecidableEq V] {x y z : V → V → ℝ}

/-- The conclusions that compose when a path absorbs a sequence of cities. -/
structure Transfer (x y : V → V → ℝ) : Prop where
  feasible : SubtourFeasible y
  grid : ∀ K, NatScaled K x → NatScaled K y
  lifts : ∀ K N : ℕ, NatScaled K x → WalkPacking y N K → WalkPacking x N K
  metric : ∀ (r : V) (c : V → V → ℝ), (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
    (∀ u v, 0 ≤ c u v) → (∀ u v t, c u t ≤ c u v + c v t) →
    ∀ (δ : ℝ), (∀ u v, u ≠ v → δ ≤ c u v) →
    ∃ D : V → V → ℝ, (∀ u v, D u v = D v u) ∧ (∀ u, D u u = 0) ∧
      (∀ u v, 0 ≤ D u v) ∧ (∀ u v t, D u t ≤ D u v + D v t) ∧
      (∀ u v, u ≠ v → δ ≤ D u v) ∧
      objective D y ≤ objective c x ∧
      (∀ l, IsTour r l → ∃ l', IsTour r l' ∧ pathCost c r l' r ≤ pathCost D r l r) ∧
      (IsLPOptimum c x → IsLPOptimum D y ∧ objective D y = objective c x)

theorem Transfer.refl (hx : SubtourFeasible x) : Transfer x x where
  feasible := hx
  grid _ h := h
  lifts _ _ _ h := h
  metric _ c h1 h2 h3 h4 _ hδ :=
    ⟨c,h1,h2,h3,h4,hδ,le_rfl,fun l hl => ⟨l,hl,le_rfl⟩,fun h => ⟨h,rfl⟩⟩

theorem Transfer.trans (h : Transfer x y) (k : Transfer y z) : Transfer x z where
  feasible := k.feasible
  grid K g := k.grid K (h.grid K g)
  lifts K N g p := h.lifts K N g (k.lifts K N (h.grid K g) p)
  metric := by
    intro r c cs cd cn ct δ cδ
    obtain ⟨D,ds,dd,dn,dt,dδ,dh,dl,do'⟩ := h.metric r c cs cd cn ct δ cδ
    obtain ⟨E,es,ed,en,et,eδ,eh,el,eo⟩ := k.metric r D ds dd dn dt δ dδ
    refine ⟨E,es,ed,en,et,eδ,eh.trans dh,fun l hl => ?_,fun ho => ?_⟩
    · obtain ⟨s,hs,hse⟩ := el l hl
      obtain ⟨t,ht,hts⟩ := dl s hs
      exact ⟨t,ht,hts.trans hse⟩
    · obtain ⟨hy,hy'⟩ := do' ho
      obtain ⟨hz,hz'⟩ := eo hy
      exact ⟨hz,hz'.trans hy'⟩

variable {n : ℕ} {p : Fin (n+1) ↪ V} {u : V}

def extend (hn : 0 < n) (hu : u ∉ cities p) (x : V → V → ℝ) :=
  straight (frame hn hu) (atPair x)

/-- No condition on the rest of the support or on the denominator of the input point. -/
theorem absorb (hx : SubtourFeasible x) (hn : 0 < n) (hu : u ∉ cities p)
    (hs : ∀ i : Fin n, x (p i.castSucc) (p i.succ) = 1)
    (ht : x u (p 0) + x u (p (Fin.last n)) = 1) : Transfer x (extend hn hu x) := by
  let S := frame hn hu
  let w : ↥(contacts p u) → ℝ := atPair x
  letI : Nontrivial V := ⟨⟨S.a,S.b,S.ne⟩⟩
  have he : initial S w (x u (p 0)) (x u (p (Fin.last n))) = x :=
    initial_eq hx hn hu hs
  have hg : ∀ e, (S.g e).1 ≠ (S.g e).2 := frame_ne hn hu
  have hpos : ∀ e, 0 ≤ w e := fun e => hx.nonneg _ _
  have hb : ∀ K, NatScaled K x → ∃ B : ↥(contacts p u) → ℕ,
      ∀ e, (B e : ℝ) = (K : ℝ) * w e := by
    intro K h
    choose d hd using h
    exact ⟨fun e => d e.val.1 e.val.2,fun e => (hd _ _).symm⟩
  have h0 : SubtourFeasible (initial S w (x u (p 0)) (x u (p (Fin.last n)))) := he.symm ▸ hx
  refine ⟨straight_feasible h0 hg hpos ht,fun K hK => ?_,fun K N hK hL => ?_,?_⟩
  · obtain ⟨B,hB⟩ := hb K hK
    exact scale_front hB S
  · obtain ⟨B,hB⟩ := hb K hK
    rw [← he]
    exact scale_back h0 hg hpos ht hB hL
  intro r c cs cd cn ct δ cδ
  have hm := metric_transfer h0 hg hpos ht r cs cd cn ct δ cδ
  rw [he] at hm
  exact hm

#print axioms absorb

end
end RailFold

/-!
## A path on the cities of a tight chain

Start at the end of the list. In the new block the first city retains its contacts.
The last city receives the contacts of all other cities of the block.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open FractionalCuts PairMeanCost Subdivision TSPRealTours
variable {V : Type} [Fintype V] [DecidableEq V] {x y z : V → V → ℝ}
variable {n : ℕ} {p : Fin (n+1) ↪ V}

/-- Two ports specify the external data. The first port is one city. -/
def Straightens (p : Fin (n+1) ↪ V) (x y : V → V → ℝ) : Prop :=
  (∀ i : Fin n, y (p i.castSucc) (p i.succ) = 1) ∧
  ∀ v, v ∉ cities p →
    (∀ w, w ∉ cities p → y v w = x v w) ∧ y v (p 0) = x v (p 0) ∧
    y v (p (Fin.last n)) = ∑ j : Fin n, x v (p j.succ)

omit [Fintype V] in
def tail {n : ℕ} (p : Fin (n+2) ↪ V) : Fin (n+1) ↪ V :=
  ⟨fun i => p i.succ,fun _ _ h => Fin.succ_injective _ (p.injective h)⟩

omit [Fintype V] in
theorem head_off {n : ℕ} (p : Fin (n+2) ↪ V) : p 0 ∉ cities (tail p) := by
  simp [eq_cities,tail,p.injective.eq_iff,eq_comm (a := (0 : Fin (n+2)))]

omit [Fintype V] in
theorem tail_off {n : ℕ} {p : Fin (n+2) ↪ V} {v : V} (h : v ∉ cities p) :
    v ∉ cities (tail p) := by
  rw [eq_cities] at h ⊢
  exact fun hh => h (let ⟨i,hi⟩ := hh; ⟨i.succ,hi⟩)

private theorem add_city {n : ℕ} {p : Fin (n+2) ↪ V} (hn : 0 < n)
    (hx : Transfer x y) (hs : Straightens (tail p) x y)
    (hu : ∑ i : Fin (n+1), x (p 0) (p i.succ) = 1) :
    Transfer x (extend hn (head_off p) y) ∧ Straightens p x (extend hn (head_off p) y) := by
  let q := tail p
  let S := frame hn (head_off p)
  let w : ↥(contacts q (p 0)) → ℝ := atPair y
  have he := initial_eq hx.feasible hn (head_off p) hs.1
  have ht : y (p 0) (q 0) + y (p 0) (q (Fin.last n)) = 1 := by
    obtain ⟨_,h1,h2⟩ := hs.2 _ (head_off p)
    rw [Fin.sum_univ_succ] at hu
    exact (congrArg₂ (· + ·) h1 h2).trans hu
  refine ⟨hx.trans (absorb hx.feasible hn (head_off p) hs.1 ht),?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact straight_link S w
    | succ i => exact straight_steps S w i
  intro v hv
  have ho := tail_off hv
  obtain ⟨hf,h0,hl⟩ := hs.2 v ho
  have hvo (i : Fin (n+1)) : v ≠ S.p i := (not_exists.mp (mt eq_cities.mpr ho)) i
  have hh (z : V) (hz : z ∉ cities q) : straight S w v z = x v z := by
    have hzo (i : Fin (n+1)) : z ≠ S.p i := (not_exists.mp (mt eq_cities.mpr hz)) i
    have h' := straight_off S w (y (p 0) (q 0)) (y (p 0) (q (Fin.last n)))
      (hvo 0) (hvo (Fin.last n)) (hzo 0) (hzo (Fin.last n))
    exact h'.trans ((congrFun (congrFun he v) z).trans (hf z hz))
  refine ⟨fun z hz => hh z (tail_off hz),hh _ (head_off p),?_⟩
  have hne : v ≠ p 0 := fun h => hv (h.symm ▸ mem_cities p 0)
  have h' := last_total S w (y (p 0) (q 0)) (y (p 0) (q (Fin.last n))) ho hne
  rw [Fin.sum_univ_succ]
  refine h'.trans (congrArg₂ (· + ·) ?_ ?_)
  · exact (congrFun (congrFun he v) S.a).trans h0
  · exact (congrFun (congrFun he v) S.b).trans hl

/-- Only the outgoing weights matter. There is no condition on the other blocks. -/
theorem outgoing_chain (hx : SubtourFeasible x) (hn : 0 < n)
    (h : ∀ i : Fin n, (∑ j, if i.castSucc < j then x (p i.castSucc) (p j) else 0) = 1) :
    ∃ y, Transfer x y ∧ Straightens p x y := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hu : ∑ i : Fin (n+1), x (p 0) (p i.succ) = 1 := by
      have h' := h 0
      rw [Fin.sum_univ_succ] at h'
      simpa using h'
    by_cases h0 : n = 0
    · subst n
      refine ⟨x,.refl hx,?_,fun v _ => ⟨fun _ _ => rfl,rfl,?_⟩⟩
      · intro i
        have hi : i = 0 := by omega
        subst i
        simpa using hu
      · rw [Fin.sum_univ_succ]
        simp
    have hh (i : Fin n) :
        (∑ j, if i.castSucc < j then x (tail p i.castSucc) (tail p j) else 0) = 1 := by
      have h' := h i.succ
      rw [Fin.sum_univ_succ] at h'
      simpa [tail,← Fin.succ_castSucc] using h'
    obtain ⟨y,hy,hp⟩ := ih (Nat.pos_of_ne_zero h0) hh
    exact ⟨_,add_city (Nat.pos_of_ne_zero h0) hy hp hu⟩

/-- Each nonempty suffix has cut weight two. This applies to the full block. -/
theorem tight_chain (hx : SubtourFeasible x) (hn : 0 < n)
    (ht : ∀ i, cutWeight x ((univ.filter (fun j => i ≤ j)).image p) = 2) :
    ∃ y, Transfer x y ∧ Straightens p x y := by
  refine outgoing_chain hx hn (fun i => TightChain.leg_outgoing hx p p.injective ht _ ?_)
  exact ne_of_lt (Fin.castSucc_lt_last i)

#print axioms tight_chain

end
end RailFold
