import BoundaryPrices.SixFlags
import BoundaryPrices.Tables
import FlagPrices

/-!
# A single flag at a cut of arbitrary size

For fixed crossing colors and crossing repairs, both shores need only local actions.
The test allows edges of the cut at the root.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V} {d : Row E}
    {A : Bool → Finset E} {o : Bool → E}
    {I J X Y : Type} {f : X → Row E} {h : Y → Row E}

/-- Ordered pairs of admissible traces are the coordinates of a binary vector. -/
def coordinates (g : E → V × V) (S : Finset V) (d : Row E)
    (A : Bool → Finset E) (o : Bool → E) (b : Bool) : Finset (Finset E) :=
  traceDomain (A b) (color d.x b ∩ border g S) (o b)

/-- Traces of a local row in each of the two colors. -/
def traces (g : E → V × V) (u : V) (S : Finset V)
    (A : Bool → Finset E) (o : Bool → E) (r : Row E) (b : Bool) :=
  Trace g u S (r.edges b) (A b) (o b)

/-- Validity is a single bilinear test for each fixed boundary assignment. -/
theorem valid_iff_pairing (hu : u ∉ S)
    (ha : ∀ b, active g u S (d.edges b) = A b) (ho : ∀ b, o b ∈ A b)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (i : X) (j : Y) :
    Valid g u (glue g S (f i) (h j)) ↔
    traceForm (coordinates g S d A o) (traces g u Sᶜ A o (h j))
      (traceVector (coordinates g S d A o) (traces g u S A o (f i))) ≠ 0 := by
  rw [local_iff_fits (hl i).1 ((hl i).2.trans (hr j).2.symm) (hr j).1
    (fun b => ((hr j).2.active b).trans (ha b)) ho]
  rw [traceForm_iff (coordinates g S d A o) (fun _ => allowed_empty _ _ _) (fun _ _ e _ e' => allowed_xor e e')
    (traces g u S A o (f i)) (traces g u Sᶜ A o (h j))
    (fun _ => trace_empty) (fun _ _ _ z z' => z.xor z') (fun _ => trace_empty)
    (fun _ _ _ z z' => z.xor z')]
  exact ⟨fun hv b T _ => hv b T,fun hv b T e =>
    hv b T (trace_mem_domain hu (hl i).1 (hl i).2 e) e⟩

open Classical in
omit [Fintype V] in
/-- The dimension bound uses only the colors, the root and the cut repair. -/
theorem flag_size (g : E → V × V) (S : Finset V) (d : Row E)
    (ho : ∀ b, o b ∈ A b) :
    let D := coordinates g S d A o
    ∀ (F : ℝ → Submodule (ZMod 2) ((↥(D false) × ↥(D true)) → ZMod 2)), Antitone F →
    ∀ T : Finset ℝ, (T.image F).card ≤
      2 ^ (width (A false) (color d.x false ∩ border g S) +
        width (A true) (color d.x true ∩ border g S)) + 1 := by
  intro D F hf T
  apply (space_count hf T).trans
  rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,pow_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul (domain_card (ho false)) (domain_card (ho true))) 1

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {p : I → ℝ} {q : J → ℝ} {l : X → I} {r : Y → J} {B : ℝ}

/-- One weighted flag decides whether the budget permits a coupling of the local actions.
The crossing repair edges can belong to both colors. -/
theorem flag_prices (hu : u ∉ S)
    (ha : ∀ b, active g u S (d.edges b) = A b) (ho : ∀ b, o b ∈ A b)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (w : E → ℝ) (C : V → (E → Bool) → ℝ) (hc : ∀ v, StarPrice (star g v) (C v))
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hs : Function.Surjective l) (ht : Function.Surjective r) :
    Pays p q l r (fun i j => Valid g u (glue g S (f i) (h j)))
      (fun i j => price w C (glue g S (f i) (h j))) B ↔
    let D := coordinates g S d A o
    ∀ (F : ℝ → Submodule (ZMod 2) ((↥(D false) × ↥(D true)) → ZMod 2))
      (T : Finset ℝ) (m : ℝ), Antitone F →
    mean p q
      (menu hs (fun i => bill g S w C (f i) +
        peak T m (fun z => traceVector D (traces g u S A o (f i)) ∈ F z)))
      (menu ht (fun j => outsideBill g S w C (h j) -
        peak T m (fun z => ¬ F z ≤ LinearMap.ker (traceForm D (traces g u Sᶜ A o (h j)))))) ≤ B := by
  exact pays_iff_flag hp hq hs ht (x := fun i =>
    traceVector (coordinates g S d A o) (traces g u S A o (f i)))
    (y := fun j => traceForm (coordinates g S d A o) (traces g u Sᶜ A o (h j)))
    (a := fun i => bill g S w C (f i)) (b := fun j => outsideBill g S w C (h j))
    (valid_iff_pairing hu ha ho hl hr)
    (fun i j _ => price_glue ((hl i).2.trans (hr j).2.symm) w C hc)

#print axioms valid_iff_pairing
#print axioms flag_size
#print axioms flag_prices

/-- The state prices are common to all boundary assignments.
An assignment has its own flag and its own common price offset. -/
theorem all_boundary_prices (hs : Proper u S)
    (hl : ∀ i, Local g u S (f i)) (hr : ∀ j, Local g u Sᶜ (h j))
    (w : E → ℝ) (C : V → (E → Bool) → ℝ) (hc : ∀ v, StarPrice (star g v) (C v)) :
    Pays p q l r (fun i j => Same g S (f i) (h j) ∧ Valid g u (glue g S (f i) (h j)))
      (fun i j => price w C (glue g S (f i) (h j))) B ↔
    ∀ a b, (∀ (d : Row E) (A : Bool → Finset E) (o : Bool → E),
      (∀ z, active g u S (d.edges z) = A z) → (∀ z, o z ∈ A z) →
      let D := coordinates g S d A o
      ∃ (F : ℝ → Submodule (ZMod 2) ((↥(D false) × ↥(D true)) → ZMod 2))
        (T : Finset ℝ) (m : ℝ), Antitone F ∧
      (∀ i, Same g S (f i) d → a (l i) ≤ bill g S w C (f i) +
        peak T m (fun z => traceVector D (traces g u S A o (f i)) ∈ F z)) ∧
      ∀ j, Same g S (h j) d → b (r j) ≤ outsideBill g S w C (h j) -
        peak T m (fun z => ¬ F z ≤ LinearMap.ker (traceForm D (traces g u Sᶜ A o (h j))))) →
      mean p q a b ≤ B := by
  classical
  rw [pays_iff]
  have pair (d : Row E) (A : Bool → Finset E) (o : Bool → E)
      (ha : ∀ z, active g u S (d.edges z) = A z) (ho : ∀ z, o z ∈ A z)
      (i : X) (hi : Same g S (f i) d) (j : Y) (hj : Same g S (h j) d) :
      Valid g u (glue g S (f i) (h j)) ↔
      traceForm (coordinates g S d A o) (traces g u Sᶜ A o (h j))
        (traceVector (coordinates g S d A o) (traces g u S A o (f i))) ≠ 0 :=
    valid_iff_pairing (f := fun _ : Unit => f i) (h := fun _ : Unit => h j) hs.1 ha ho
      (fun _ => ⟨hl i,hi⟩) (fun _ => ⟨hr j,hj⟩) () ()
  constructor
  · intro H a b hab
    apply H
    rintro i j ⟨he,hv⟩
    let d := glue g S (f i) (h j)
    let A (z) := active g u S (d.edges z)
    choose o ho using fun z => hv.active_ports hs.1 hs.2.1 hs.2.2 z
    obtain ⟨F,T,m,_,ha,hb⟩ := hab d A o (fun _ => rfl) ho
    have hj : Same g S (h j) d := glue_same.symm
    have hi := he.trans hj
    have hp := (pair d A o (fun _ => rfl) ho i hi j hj).mp hv
    let D := coordinates g S d A o
    have he' := peak_mono T m
      (P := fun t => traceVector D (traces g u S A o (f i)) ∈ F t)
      (Q := fun t => ¬ F t ≤ LinearMap.ker (traceForm D (traces g u Sᶜ A o (h j))))
      fun _ hx hk => hp (LinearMap.mem_ker.mp (hk hx))
    rw [price_glue he w C hc]
    change _ ≤ _ + outsideBill g S w C (h j)
    linarith only [ha i hi,hb j hj,he']
  intro H a b hab
  apply H
  intro d A o ha ho
  let D := coordinates g S d A o
  let L := { i // Same g S (f i) d }
  let R := { j // Same g S (h j) d }
  let x (i : L) := traceVector D (traces g u S A o (f i.val))
  let y (j : R) := traceForm D (traces g u Sᶜ A o (h j.val))
  obtain ⟨F,T,m,hF,hx,hy⟩ := span_prices (x := x) (y := y)
    (fun i : L => a (l i.val) - bill g S w C (f i.val))
    (fun j : R => outsideBill g S w C (h j.val) - b (r j.val)) fun i j hxy => by
      have he := i.property.trans j.property.symm
      have hv := (pair d A o ha ho _ i.property _ j.property).mpr hxy
      have ht := hab i.val j.val ⟨he,hv⟩
      rw [price_glue he w C hc] at ht
      dsimp only [outsideBill]
      linarith
  refine ⟨F,T,m,hF,fun i hi => ?_,fun j hj => ?_⟩
  · have hn := hx ⟨i,hi⟩
    exact sub_le_iff_le_add'.mp hn
  have hn := hy ⟨j,hj⟩
  exact le_sub_comm.mp hn

#print axioms all_boundary_prices

end
end RailBridge.ShorePrice
