import TripleParityJoin
import ParityTour

/-!
# Three-block tour template

Three blocks connect through three edge lists that have zero total parity.
Each block has an active connected graph and a passive connected graph.
The three block partitions and the edge lists give a tour.
-/

namespace RailBridge

open Finset
open scoped BigOperators

def edgeParity {W : Type} (L : List (W × W)) (f : W → ZMod 2) : ZMod 2 :=
  (L.map fun e => f e.1 + f e.2).sum

noncomputable def edgeCost {W : Type} (c : W → W → ℝ) (L : List (W × W)) : ℝ :=
  (L.map fun e => c e.1 e.2).sum

def aLift {A B C : Type} (f : A → ZMod 2) : A ⊕ B ⊕ C → ZMod 2
  | Sum.inl a => f a
  | Sum.inr _ => 0

def bLift {A B C : Type} (f : B → ZMod 2) : A ⊕ B ⊕ C → ZMod 2
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl b) => f b
  | Sum.inr (Sum.inr _) => 0

def cLift {A B C : Type} (f : C → ZMod 2) : A ⊕ B ⊕ C → ZMod 2
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr c) => f c

private theorem edgeParity_add {W : Type} (L : List (W × W)) (f g : W → ZMod 2) :
    edgeParity L (f + g) = edgeParity L f + edgeParity L g := by
  induction L with
  | nil => simp [edgeParity]
  | cons e t ih =>
    simp only [edgeParity, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
    rw [ih]
    ac_rfl

private theorem aLift_add {A B C : Type} (f g : A → ZMod 2) :
    aLift (B := B) (C := C) (f + g) = aLift f + aLift g := by
  funext x
  rcases x with a | b | c <;> simp [aLift]

private theorem bLift_add {A B C : Type} (f g : B → ZMod 2) :
    bLift (A := A) (C := C) (f + g) = bLift f + bLift g := by
  funext x
  rcases x with a | b | c <;> simp [bLift]

private theorem cLift_add {A B C : Type} (f g : C → ZMod 2) :
    cLift (A := A) (B := B) (f + g) = cLift f + cLift g := by
  funext x
  rcases x with a | b | c <;> simp [cLift]

private theorem lift_decomp {A B C : Type} (f : A ⊕ B ⊕ C → ZMod 2) :
    f = aLift (fun a => f (.inl a)) +
      bLift (fun b => f (.inr (.inl b))) +
      cLift (fun c => f (.inr (.inr c))) := by
  funext x
  rcases x with a | b | c <;> simp [aLift, bLift, cLift]

private theorem sum_fin_get {α M : Type} [AddCommMonoid M] (L : List α) (φ : α → M) :
    (∑ k : Fin L.length, φ (L.get k)) = (L.map φ).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp [Fin.sum_univ_succ, ih]

/-- Give a metric tour on `A ⊕ B ⊕ C` from three edge lists and two connected
graphs on each block. -/
theorem triangle_template
    {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {EA FA EB FB EC FC : Type}
    [Fintype EA] [Fintype FA] [Fintype EB] [Fintype FB] [Fintype EC] [Fintype FC]
    (L : Fin 3 → List ((A ⊕ B ⊕ C) × (A ⊕ B ⊕ C)))
    (hevA : ∀ i, edgeParity (L i) (aLift fun _ => 1) = 0)
    (hevB : ∀ i, edgeParity (L i) (bLift fun _ => 1) = 0)
    (hevC : ∀ i, edgeParity (L i) (cLift fun _ => 1) = 0)
    (htotal : ∀ f, edgeParity (L 0) f + edgeParity (L 1) f + edgeParity (L 2) f = 0)
    (hconn : ∀ (i : Fin 3) (x y z : Bool),
      (∀ e ∈ L i,
        Sum.elim (fun _ : A => x) (Sum.elim (fun _ : B => y) (fun _ : C => z)) e.1 =
          Sum.elim (fun _ : A => x) (Sum.elim (fun _ : B => y) (fun _ : C => z)) e.2) →
      x = y ∧ y = z)
    (a0 a1 : A) (b0 b1 : B) (c0 c1 : C)
    (ha : ∃ i, ∀ f : A → ZMod 2, edgeParity (L i) (aLift f) = f a0 + f a1)
    (hb : ∃ i, ∀ f : B → ZMod 2, edgeParity (L i) (bLift f) = f b0 + f b1)
    (hcend : ∃ i, ∀ f : C → ZMod 2, edgeParity (L i) (cLift f) = f c0 + f c1)
    (c : (A ⊕ B ⊕ C) → (A ⊕ B ⊕ C) → ℝ)
    (hc_symm : ∀ u v, c u v = c v u)
    (hc_diag : ∀ u, c u u = 0)
    (hc_tri : ∀ u v w, c u w ≤ c u v + c v w)
    (r : A ⊕ B ⊕ C)
    (gA : EA → A × A) (pA : FA → A × A)
    (hgA_conn : ∀ f : A → Bool, (∀ e, f (gA e).1 = f (gA e).2) → ∀ u v, f u = f v)
    (hpA_conn : ∀ f : A → Bool, (∀ e, f (pA e).1 = f (pA e).2) → ∀ u v, f u = f v)
    (hgA_par : ∀ f : A → ZMod 2, (∑ e, (f (gA e).1 + f (gA e).2)) = f a0 + f a1)
    (gB : EB → B × B) (pB : FB → B × B)
    (hgB_conn : ∀ f : B → Bool, (∀ e, f (gB e).1 = f (gB e).2) → ∀ u v, f u = f v)
    (hpB_conn : ∀ f : B → Bool, (∀ e, f (pB e).1 = f (pB e).2) → ∀ u v, f u = f v)
    (hgB_par : ∀ f : B → ZMod 2, (∑ e, (f (gB e).1 + f (gB e).2)) = f b0 + f b1)
    (gC : EC → C × C) (pC : FC → C × C)
    (hgC_conn : ∀ f : C → Bool, (∀ e, f (gC e).1 = f (gC e).2) → ∀ u v, f u = f v)
    (hpC_conn : ∀ f : C → Bool, (∀ e, f (pC e).1 = f (pC e).2) → ∀ u v, f u = f v)
    (hgC_par : ∀ f : C → ZMod 2, (∑ e, (f (gC e).1 + f (gC e).2)) = f c0 + f c1) :
    ∃ l, TSPRealTours.IsTour r l ∧
      3 * TSPRealTours.pathCost c r l r ≤
        (∑ i : Fin 3, edgeCost c (L i)) +
          2 * ((∑ e, c (.inl (gA e).1) (.inl (gA e).2)) +
            (∑ e, c (.inl (pA e).1) (.inl (pA e).2)) +
            (∑ e, c (.inr (.inl (gB e).1)) (.inr (.inl (gB e).2))) +
            (∑ e, c (.inr (.inl (pB e).1)) (.inr (.inl (pB e).2))) +
            (∑ e, c (.inr (.inr (gC e).1)) (.inr (.inr (gC e).2))) +
            (∑ e, c (.inr (.inr (pC e).1)) (.inr (.inr (pC e).2)))) := by
  classical
  let inA : A → A ⊕ B ⊕ C := Sum.inl
  let inB : B → A ⊕ B ⊕ C := fun b => Sum.inr (Sum.inl b)
  let inC : C → A ⊕ B ⊕ C := fun x => Sum.inr (Sum.inr x)
  obtain ⟨GA, instGA, TA, hTA_conn, hTA_par, hTA_cost⟩ :=
    three_graph_partition gA pA hgA_conn hpA_conn
      (fun u v => c (inA u) (inA v))
      (fun i f => edgeParity (L i) (aLift f))
      (fun i f g => by dsimp only; rw [aLift_add, edgeParity_add])
      hevA
      (fun f => htotal (aLift f))
      (by
        obtain ⟨i, hi⟩ := ha
        exact ⟨i, fun f => by dsimp only; rw [hi f, hgA_par f]⟩)
  obtain ⟨GB, instGB, TB, hTB_conn, hTB_par, hTB_cost⟩ :=
    three_graph_partition gB pB hgB_conn hpB_conn
      (fun u v => c (inB u) (inB v))
      (fun i f => edgeParity (L i) (bLift f))
      (fun i f g => by dsimp only; rw [bLift_add, edgeParity_add])
      hevB
      (fun f => htotal (bLift f))
      (by
        obtain ⟨i, hi⟩ := hb
        exact ⟨i, fun f => by dsimp only; rw [hi f, hgB_par f]⟩)
  obtain ⟨GC, instGC, TC, hTC_conn, hTC_par, hTC_cost⟩ :=
    three_graph_partition gC pC hgC_conn hpC_conn
      (fun u v => c (inC u) (inC v))
      (fun i f => edgeParity (L i) (cLift f))
      (fun i f g => by dsimp only; rw [cLift_add, edgeParity_add])
      hevC
      (fun f => htotal (cLift f))
      (by
        obtain ⟨i, hi⟩ := hcend
        exact ⟨i, fun f => by dsimp only; rw [hi f, hgC_par f]⟩)
  haveI : Nontrivial (A ⊕ B ⊕ C) := by
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨⟨inA a, inB b, by simp [inA, inB]⟩⟩
  let E : Fin 3 → Type := fun i => Fin (L i).length ⊕ GA i ⊕ GB i ⊕ GC i
  let ends : ∀ i, E i → (A ⊕ B ⊕ C) × (A ⊕ B ⊕ C) := fun i =>
    Sum.elim (fun k => (L i).get k)
      (Sum.elim (fun e => (inA (TA i e).1, inA (TA i e).2))
        (Sum.elim (fun e => (inB (TB i e).1, inB (TB i e).2))
          (fun e => (inC (TC i e).1, inC (TC i e).2))))
  have htour : ∀ i : Fin 3,
      ∃ l, TSPRealTours.IsTour r l ∧
        TSPRealTours.pathCost c r l r ≤
          edgeCost c (L i) +
            (∑ e : GA i, c (inA (TA i e).1) (inA (TA i e).2)) +
            (∑ e : GB i, c (inB (TB i e).1) (inB (TB i e).2)) +
            (∑ e : GC i, c (inC (TC i e).1) (inC (TC i e).2)) := by
    intro i
    letI : Fintype (GA i) := instGA i
    letI : Fintype (GB i) := instGB i
    letI : Fintype (GC i) := instGC i
    have heven : ∀ f : A ⊕ B ⊕ C → ZMod 2,
        (∑ e : E i, (f (ends i e).1 + f (ends i e).2)) = 0 := by
      intro f
      dsimp only [E, ends]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_fin_get (L i) (fun e => f e.1 + f e.2)]
      change edgeParity (L i) f +
        ((∑ e : GA i, ((fun a => f (inA a)) (TA i e).1 + (fun a => f (inA a)) (TA i e).2)) +
          ((∑ e : GB i, ((fun b => f (inB b)) (TB i e).1 + (fun b => f (inB b)) (TB i e).2)) +
            (∑ e : GC i, ((fun x => f (inC x)) (TC i e).1 + (fun x => f (inC x)) (TC i e).2)))) = 0
      rw [hTA_par i (fun a => f (inA a)), hTB_par i (fun b => f (inB b)),
        hTC_par i (fun x => f (inC x))]
      have hsplit : edgeParity (L i) f =
          edgeParity (L i) (aLift fun a => f (inA a)) +
            edgeParity (L i) (bLift fun b => f (inB b)) +
            edgeParity (L i) (cLift fun x => f (inC x)) := by
        conv_lhs => rw [lift_decomp f]
        rw [edgeParity_add, edgeParity_add]
      rw [hsplit]
      set sA := edgeParity (L i) (aLift fun a => f (inA a))
      set sB := edgeParity (L i) (bLift fun b => f (inB b))
      set sC := edgeParity (L i) (cLift fun x => f (inC x))
      calc
        sA + sB + sC + (sA + (sB + sC)) = (sA + sA) + (sB + sB) + (sC + sC) := by ac_rfl
        _ = 0 := by simp [zmod_two_double]
    have hconn_i : ∀ f : A ⊕ B ⊕ C → Bool,
        (∀ e : E i, f (ends i e).1 = f (ends i e).2) → ∀ u v, f u = f v := by
      intro f hf
      obtain ⟨a⟩ := ‹Nonempty A›
      obtain ⟨b⟩ := ‹Nonempty B›
      obtain ⟨x⟩ := ‹Nonempty C›
      have hfa : ∀ u : A, f (inA u) = f (inA a) := fun u =>
        hTA_conn i (fun t => f (inA t)) (fun e => hf (.inr (.inl e))) u a
      have hfb : ∀ u : B, f (inB u) = f (inB b) := fun u =>
        hTB_conn i (fun t => f (inB t)) (fun e => hf (.inr (.inr (.inl e)))) u b
      have hfc : ∀ u : C, f (inC u) = f (inC x) := fun u =>
        hTC_conn i (fun t => f (inC t)) (fun e => hf (.inr (.inr (.inr e)))) u x
      have hf_eq : ∀ w : A ⊕ B ⊕ C,
          f w = Sum.elim (fun _ : A => f (inA a))
            (Sum.elim (fun _ : B => f (inB b)) (fun _ : C => f (inC x))) w := by
        intro w
        rcases w with u | u | u
        · exact hfa u
        · exact hfb u
        · exact hfc u
      have hxyz : f (inA a) = f (inB b) ∧ f (inB b) = f (inC x) := by
        apply hconn i (f (inA a)) (f (inB b)) (f (inC x))
        intro e he
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp he
        rw [← hf_eq, ← hf_eq]
        exact hf (.inl k)
      intro u v
      rw [hf_eq u, hf_eq v]
      rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;> simp [hxyz.1, hxyz.2]
    obtain ⟨l, hl, hcost⟩ := parity_tour r (ends i) heven hconn_i
    refine ⟨l, hl, (hcost c hc_symm hc_diag hc_tri).trans_eq ?_⟩
    dsimp only [E, ends]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [sum_fin_get (L i) (fun e => c e.1 e.2)]
    change edgeCost c (L i) +
        ((∑ e : GA i, c (inA (TA i e).1) (inA (TA i e).2)) +
          ((∑ e : GB i, c (inB (TB i e).1) (inB (TB i e).2)) +
            (∑ e : GC i, c (inC (TC i e).1) (inC (TC i e).2)))) = _
    ring
  choose l hl hcost using htour
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_min_image (univ : Finset (Fin 3)) (fun i => TSPRealTours.pathCost c r (l i) r)
      univ_nonempty
  refine ⟨l i₀, hl i₀, ?_⟩
  have hle_sum :
      3 * TSPRealTours.pathCost c r (l i₀) r ≤
        ∑ i : Fin 3, TSPRealTours.pathCost c r (l i) r := by
    have hconst :
        3 * TSPRealTours.pathCost c r (l i₀) r =
          ∑ _i : Fin 3, TSPRealTours.pathCost c r (l i₀) r := by
      rw [Fin.sum_univ_three]
      ring
    rw [hconst]
    exact Finset.sum_le_sum fun i _ => hi₀ i (mem_univ i)
  have hsum_le :
      (∑ i : Fin 3, TSPRealTours.pathCost c r (l i) r) ≤
        (∑ i : Fin 3, edgeCost c (L i)) +
          (∑ i : Fin 3, ∑ e : GA i, c (inA (TA i e).1) (inA (TA i e).2)) +
          (∑ i : Fin 3, ∑ e : GB i, c (inB (TB i e).1) (inB (TB i e).2)) +
          (∑ i : Fin 3, ∑ e : GC i, c (inC (TC i e).1) (inC (TC i e).2)) := by
    calc
      (∑ i : Fin 3, TSPRealTours.pathCost c r (l i) r)
          ≤ ∑ i : Fin 3,
              (edgeCost c (L i) +
                (∑ e : GA i, c (inA (TA i e).1) (inA (TA i e).2)) +
                (∑ e : GB i, c (inB (TB i e).1) (inB (TB i e).2)) +
                (∑ e : GC i, c (inC (TC i e).1) (inC (TC i e).2))) :=
            Finset.sum_le_sum fun i _ => hcost i
      _ = _ := by
            simp only [Finset.sum_add_distrib]
  linarith [hle_sum, hsum_le, hTA_cost, hTB_cost, hTC_cost]

#print axioms triangle_template

end RailBridge
