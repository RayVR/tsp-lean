import SubtourMoments

/-!
Subdivision replaces one forced edge by a two-edge path through a new vertex.
-/

namespace SubdivideSA

open Finset LiteralLifting LiftedSubtour

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The projected matrix after subdivision of the edge between `a` and `b`. -/
def matrix (a b : V) (x : V → V → ℝ) : Option V → Option V → ℝ
  | some u, some v =>
      if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 0 else x u v
  | none, some v => if v = a ∨ v = b then 1 else 0
  | some u, none => if u = a ∨ u = b then 1 else 0
  | none, none => 0

def scaledMatrix (q : ℝ) (a b : V) (x : V → V → ℝ) :
    Option V → Option V → ℝ
  | some u, some v =>
      if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 0 else x u v
  | none, some v => if v = a ∨ v = b then q else 0
  | some u, none => if u = a ∨ u = b then q else 0
  | none, none => 0

omit [Fintype V] in
private theorem scaledMatrix_one (a b : V) (x : V → V → ℝ) :
    scaledMatrix 1 a b x = matrix a b x := by
  funext u v
  cases u <;> cases v <;> rfl

private theorem two_point_sum (q : ℝ) {a b : V} (hab : a ≠ b) :
    (∑ v : V, if v = a ∨ v = b then q else 0) = 2 * q := by
  calc
    (∑ v : V, if v = a ∨ v = b then q else 0) =
        ∑ v : V, ((if a = v then q else 0) + (if b = v then q else 0)) := by
      apply sum_congr rfl
      intro v hv
      by_cases hva : v = a
      · subst v
        simp [hab,hab.symm]
      · by_cases hvb : v = b
        · subst v
          simp [hab,hab.symm]
        · have hav : a ≠ v := Ne.symm hva
          have hbv : b ≠ v := Ne.symm hvb
          simp [hva,hvb,hav,hbv]
    _ = 2 * q := by simp [sum_add_distrib]; ring

private theorem sum_remove (x : V → ℝ) (b : V) :
    (∑ v : V, if v = b then 0 else x v) = (∑ v : V, x v) - x b := by
  calc
    (∑ v : V, if v = b then 0 else x v) =
        ∑ v : V, (x v - if v = b then x b else 0) := by
      apply sum_congr rfl
      intro v hv
      by_cases hvb : v = b <;> simp [hvb]
    _ = (∑ v : V, x v) - x b := by rw [sum_sub_distrib]; simp

theorem scaledMatrix_row_sum {q : ℝ} {a b : V} (hab : a ≠ b)
    {x : V → V → ℝ} (hrow : ∀ u, ∑ v, x u v = 2 * q)
    (hsymm : ∀ u v, x u v = x v u)
    (hforced : x a b = q) (u : Option V) :
    ∑ v : Option V, scaledMatrix q a b x u v = 2 * q := by
  rw [Fintype.sum_option]
  cases u with
  | none =>
      simp only [scaledMatrix,zero_add]
      exact two_point_sum q hab
  | some u =>
      by_cases hua : u = a
      · subst u
        have hba : b ≠ a := hab.symm
        have hsum :
            (∑ v : V, scaledMatrix q a b x (some a) (some v)) =
              (∑ v : V, if v = b then 0 else x a v) := by
          apply sum_congr rfl
          intro v hv
          by_cases hvb : v = b <;> simp [scaledMatrix,hvb,hab,hba]
        rw [scaledMatrix,if_pos (Or.inl rfl),hsum,sum_remove,hrow a,hforced]
        ring
      · by_cases hub : u = b
        · subst u
          have hsymm := hsymm b a
          have hba : x b a = q := hsymm.trans hforced
          have hsum :
              (∑ v : V, scaledMatrix q a b x (some b) (some v)) =
                (∑ v : V, if v = a then 0 else x b v) := by
            apply sum_congr rfl
            intro v hv
            by_cases hva : v = a <;> simp [scaledMatrix,hva,hab,hua]
          rw [scaledMatrix,if_pos (Or.inr rfl),hsum,sum_remove,hrow b,hba]
          ring
        · have hsum :
              (∑ v : V, scaledMatrix q a b x (some u) (some v)) = ∑ v : V, x u v := by
            apply sum_congr rfl
            intro v hv
            simp [scaledMatrix,hua,hub]
          rw [scaledMatrix,if_neg (by simp [hua,hub]),hsum,hrow u,zero_add]

private theorem double_sum_remove_pair (g : V → V → ℝ) {a b : V} (hab : a ≠ b) :
    (∑ u : V, ∑ v : V,
      if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 0 else g u v) =
      (∑ u : V, ∑ v : V, g u v) - g a b - g b a := by
  have hrow (u : V) :
      (∑ v : V, if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 0 else g u v) =
        (∑ v : V, g u v) - (if a = u then g a b else 0) -
          (if b = u then g b a else 0) := by
    by_cases hua : u = a
    · subst u
      have hEq :
          (∑ v : V, if (a = a ∧ v = b) ∨ (a = b ∧ v = a) then 0 else g a v) =
            ∑ v : V, if v = b then 0 else g a v := by
        apply sum_congr rfl
        intro v hv
        by_cases hvb : v = b <;> simp [hvb,hab]
      rw [hEq]
      rw [sum_remove]
      simp [hab,hab.symm]
    · by_cases hub : u = b
      · subst u
        have hEq :
            (∑ v : V, if (b = a ∧ v = b) ∨ (b = b ∧ v = a) then 0 else g b v) =
              ∑ v : V, if v = a then 0 else g b v := by
          apply sum_congr rfl
          intro v hv
          by_cases hva : v = a <;> simp [hva,hab,hab.symm]
        rw [hEq]
        rw [sum_remove]
        simp [hab,hab.symm]
      · simp [hua,hub,Ne.symm hua,Ne.symm hub]
  calc
    _ = ∑ u : V, ((∑ v : V, g u v) - (if a = u then g a b else 0) -
        (if b = u then g b a else 0)) := sum_congr rfl fun u _ => hrow u
    _ = _ := by rw [sum_sub_distrib,sum_sub_distrib]; simp

private def cutMass {W : Type*} [Fintype W]
    (x : W → W → ℝ) (f : W → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : W, ∑ v : W, if f u ≠ f v then x u v else 0

private theorem cross_two_point (q : ℝ) {a b : V} (hab : a ≠ b)
    (z : Bool) (h : V → Bool) :
    (∑ v : V, if z ≠ h v then (if v = a ∨ v = b then q else 0) else 0) =
      (if z ≠ h a then q else 0) + (if z ≠ h b then q else 0) := by
  calc
    _ = ∑ v : V, if v = a ∨ v = b then (if z ≠ h v then q else 0) else 0 := by
      apply sum_congr rfl
      intro v hv
      by_cases hc : z ≠ h v <;> by_cases hp : v = a ∨ v = b <;> simp [hc,hp]
    _ = ∑ v : V, ((if a = v then (if z ≠ h a then q else 0) else 0) +
        (if b = v then (if z ≠ h b then q else 0) else 0)) := by
      apply sum_congr rfl
      intro v hv
      by_cases hva : v = a
      · subst v
        simp [hab,hab.symm]
      · by_cases hvb : v = b
        · subst v
          simp [hab,hab.symm]
        · have hav : a ≠ v := Ne.symm hva
          have hbv : b ≠ v := Ne.symm hvb
          simp [hva,hvb,hav,hbv]
    _ = _ := by simp [sum_add_distrib]

private theorem cutMass_scaled {q : ℝ} {a b : V} (hab : a ≠ b)
    {x : V → V → ℝ} (hx : feasible q x) (hforced : x a b = q)
    (f : Option V → Bool) :
    cutMass (scaledMatrix q a b x) f =
      cutMass x (fun u => f (some u)) +
        ((if f none ≠ f (some a) then q else 0) +
          (if f none ≠ f (some b) then q else 0) -
          (if f (some a) ≠ f (some b) then q else 0)) := by
  let g : V → V → ℝ := fun u v =>
    if f (some u) ≠ f (some v) then x u v else 0
  have hold :
      (∑ u : V, ∑ v : V,
        if f (some u) ≠ f (some v) then scaledMatrix q a b x (some u) (some v) else 0) =
        (∑ u : V, ∑ v : V, g u v) - g a b - g b a := by
    rw [← double_sum_remove_pair g hab]
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    by_cases hc : f (some u) ≠ f (some v)
    · simp [g,scaledMatrix,hc]
    · have heq : f (some u) = f (some v) := not_ne_iff.mp hc
      simp [g,scaledMatrix,hc,heq]
  have hba : x b a = q := (hx.symm b a).trans hforced
  unfold cutMass
  simp_rw [Fintype.sum_option]
  simp only [scaledMatrix,zero_add]
  rw [cross_two_point q hab (f none) (fun u => f (some u))]
  have hreverse :
      (∑ u : V, if f (some u) ≠ f none then (if u = a ∨ u = b then q else 0) else 0) =
        (if f none ≠ f (some a) then q else 0) +
          (if f none ≠ f (some b) then q else 0) := by
    calc
      _ = ∑ u : V, if f none ≠ f (some u) then
          (if u = a ∨ u = b then q else 0) else 0 := by
        apply sum_congr rfl
        intro u hu
        by_cases hc : f (some u) ≠ f none
        · simp [hc,Ne.symm hc]
        · have heq : f (some u) = f none := not_ne_iff.mp hc
          simp [hc,heq]
      _ = _ := cross_two_point q hab (f none) (fun u => f (some u))
  have hold' := hold
  simp only [scaledMatrix] at hold'
  rw [sum_add_distrib,hreverse,hold']
  dsimp only [g]
  rw [hforced,hba]
  have hcross :
      (if f (some b) ≠ f (some a) then q else 0) =
        if f (some a) ≠ f (some b) then q else 0 := by
    by_cases hc : f (some a) ≠ f (some b)
    · simp [hc,Ne.symm hc]
    · have heq : f (some a) = f (some b) := not_ne_iff.mp hc
      simp [hc,heq]
  rw [hcross]
  simp
  ring

private theorem cutMass_scaled_ge {q : ℝ} {a b : V} (hab : a ≠ b)
    {x : V → V → ℝ} (hx : feasible q x) (hforced : x a b = q)
    (f : Option V → Bool) :
    cutMass x (fun u => f (some u)) ≤ cutMass (scaledMatrix q a b x) f := by
  rw [cutMass_scaled hab hx hforced]
  have hq := hx.nonneg_q
  cases hn : f none <;> cases ha : f (some a) <;> cases hb : f (some b) <;>
    simp [hn,ha,hb] <;> linarith

theorem scaledMatrix_feasible {q : ℝ} {a b : V} (hab : a ≠ b)
    {x : V → V → ℝ} (hx : feasible q x) (hforced : x a b = q) :
    feasible q (scaledMatrix q a b x) where
  nonneg_q := hx.nonneg_q
  nonneg_x := by
    intro u v
    cases u <;> cases v <;> simp only [scaledMatrix]
    · exact le_rfl
    · split <;> simp_all [hx.nonneg_q]
    · split <;> simp_all [hx.nonneg_q]
    · split
      · exact le_rfl
      · exact hx.nonneg_x _ _
  le_q := by
    intro u v
    cases u <;> cases v <;> simp only [scaledMatrix]
    · exact hx.nonneg_q
    · split <;> simp_all [hx.nonneg_q]
    · split <;> simp_all [hx.nonneg_q]
    · split
      · exact hx.nonneg_q
      · exact hx.le_q _ _
  symm := by
    intro u v
    cases u with
    | none => cases v <;> rfl
    | some u =>
        cases v with
        | none => rfl
        | some v =>
            simp only [scaledMatrix]
            by_cases hcut : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
            · rcases hcut with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [scaledMatrix]
            · have hcut' : ¬((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := by
                simpa [and_comm,or_comm] using hcut
              simp [hcut,hcut',hx.symm]
  diag := by
    intro u
    cases u with
    | none => rfl
    | some u => simp [scaledMatrix,hx.diag]
  row_sum := scaledMatrix_row_sum hab hx.row_sum hx.symm hforced
  subtour := by
    intro f hf
    simp only [sum_filter]
    change 2 * q ≤ cutMass (scaledMatrix q a b x) f
    by_cases hold : ∃ u v : V, f (some u) ≠ f (some v)
    · have hlower := hx.subtour (fun u => f (some u)) hold
      simp only [sum_filter] at hlower
      change 2 * q ≤ cutMass x (fun u => f (some u)) at hlower
      exact hlower.trans (cutMass_scaled_ge hab hx hforced f)
    · have hsame : ∀ u v : V, f (some u) = f (some v) := by
        intro u v
        by_cases huv : f (some u) = f (some v)
        · exact huv
        · exact False.elim (hold ⟨u,v,huv⟩)
      have hna : f none ≠ f (some a) := by
        intro hna
        obtain ⟨u,v,huv⟩ := hf
        have hall : ∀ w : Option V, f w = f (some a) := by
          intro w
          cases w with
          | none => exact hna
          | some w => exact hsame w a
        exact huv ((hall u).trans (hall v).symm)
      have hnb : f none ≠ f (some b) := by
        intro hnb
        exact hna (hnb.trans (hsame b a))
      rw [cutMass_scaled hab hx hforced]
      have holdzero : cutMass x (fun u => f (some u)) = 0 := by
        unfold cutMass
        have hz :
            (∑ u : V, ∑ v : V,
              if f (some u) ≠ f (some v) then x u v else 0) = 0 := by
          apply sum_eq_zero
          intro u hu
          apply sum_eq_zero
          intro v hv
          rw [if_neg (fun h => h (hsame u v))]
        rw [hz,mul_zero]
      rw [holdzero]
      simp [hna,hnb,hsame a b]
      ring_nf
      exact le_rfl

inductive ArcImage (V : Type*) where
  | fixed
  | zero
  | old (e : V × V)
  deriving DecidableEq

def arcImage (a b : V) : Option V × Option V → ArcImage V
  | (some u, some v) =>
      if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then .zero else .old (u,v)
  | (none, some v) => if v = a ∨ v = b then .fixed else .zero
  | (some u, none) => if u = a ∨ u = b then .fixed else .zero
  | (none, none) => .zero

def allowed (a b : V) (S : Finset (Option V × Option V)) : Prop :=
  ∀ e ∈ S, arcImage a b e ≠ .zero

local instance allowedDecidable (a b : V) (S : Finset (Option V × Option V)) :
    Decidable (allowed a b S) := Classical.propDecidable _

def oldSet (a b : V) (S : Finset (Option V × Option V)) : Finset (V × V) :=
  S.biUnion fun e => match arcImage a b e with
    | .old p => {p}
    | _ => ∅

def moment (a b : V) (m : Finset (V × V) → ℝ)
    (S : Finset (Option V × Option V)) : ℝ :=
  by
    classical
    exact if allowed a b S then m (oldSet a b S) else 0

omit [Fintype V] in
theorem allowed_union (a b : V) (S T : Finset (Option V × Option V)) :
    allowed a b (S ∪ T) ↔ allowed a b S ∧ allowed a b T := by
  constructor
  · intro h
    exact ⟨fun e he => h e (mem_union_left T he),
      fun e he => h e (mem_union_right S he)⟩
  · rintro ⟨hS,hT⟩ e he
    rcases mem_union.mp he with he | he
    · exact hS e he
    · exact hT e he

omit [Fintype V] in
theorem oldSet_union (a b : V) (S T : Finset (Option V × Option V)) :
    oldSet a b (S ∪ T) = oldSet a b S ∪ oldSet a b T := by
  ext p
  simp only [oldSet,mem_biUnion,mem_union]
  constructor
  · rintro ⟨e,he,hp⟩
    rcases he with he | he
    · exact Or.inl ⟨e,he,hp⟩
    · exact Or.inr ⟨e,he,hp⟩
  · rintro (⟨e,he,hp⟩ | ⟨e,he,hp⟩)
    · exact ⟨e,Or.inl he,hp⟩
    · exact ⟨e,Or.inr he,hp⟩

private def oldNeg (a b : V) : List (Option V × Option V) → Option (List (V × V))
  | [] => some []
  | e :: N =>
      match arcImage a b e, oldNeg a b N with
      | .fixed, _ => none
      | _, none => none
      | .zero, some K => some K
      | .old p, some K => some (p :: K)

omit [Fintype V] in
private theorem allowed_insert_iff (a b : V) (e : Option V × Option V)
    (S : Finset (Option V × Option V)) :
    allowed a b (insert e S) ↔ arcImage a b e ≠ .zero ∧ allowed a b S := by
  simp [allowed]

omit [Fintype V] in
private theorem oldSet_insert_fixed (a b : V) {e : Option V × Option V}
    (he : arcImage a b e = .fixed) (S : Finset (Option V × Option V)) :
    oldSet a b (insert e S) = oldSet a b S := by
  simp [oldSet,he]

omit [Fintype V] in
private theorem oldSet_insert_zero (a b : V) {e : Option V × Option V}
    (he : arcImage a b e = .zero) (S : Finset (Option V × Option V)) :
    oldSet a b (insert e S) = oldSet a b S := by
  simp [oldSet,he]

omit [Fintype V] in
private theorem oldSet_insert_old (a b : V) {e : Option V × Option V} {p : V × V}
    (he : arcImage a b e = .old p) (S : Finset (Option V × Option V)) :
    oldSet a b (insert e S) = insert p (oldSet a b S) := by
  rw [oldSet,biUnion_insert]
  simp [he,oldSet,insert_eq]

omit [Fintype V] in
theorem oldSet_card_le (a b : V) (S : Finset (Option V × Option V)) :
    (oldSet a b S).card ≤ S.card := by
  unfold oldSet
  refine card_biUnion_le.trans ?_
  calc
    (∑ e ∈ S, #(match arcImage a b e with
      | .old p => {p}
      | _ => ∅)) ≤ ∑ _e ∈ S, 1 := by
        apply sum_le_sum
        intro e he
        cases h : arcImage a b e <;> simp [h]
    _ = S.card := by simp

private theorem fixed_of_one {t : ℕ} {m : Finset (V × V) → ℝ}
    (hm : Signed t m) {e : V × V} (he : m {e} = 1) :
    ∀ S : Finset (V × V), S.card ≤ t → m (insert e S) = m S := by
  intro S hS
  induction S using Finset.induction_on with
  | empty => simpa [hm.normalized] using he
  | @insert f T hf ih =>
      have hT : T.card + 1 ≤ t := by
        rwa [card_insert_of_not_mem hf] at hS
      have hprev := ih (by omega)
      have hF := hm.tests T [e] (by simpa using hT)
      have hq : eval m T [e] = 0 := by simp [eval,hprev]
      have hge : 0 ≤ eval m (insert f T) [e] := hF.nonneg_x f.1 f.2
      have hle : eval m (insert f T) [e] ≤ 0 := by
        simpa [hq] using hF.le_q f.1 f.2
      have hz : eval m (insert f T) [e] = 0 := le_antisymm hle hge
      simpa only [eval,insert_comm] using (sub_eq_zero.mp hz).symm

omit [Fintype V] in
private theorem eval_fixed {t : ℕ} {m : Finset (V × V) → ℝ} {e : V × V}
    (he : ∀ S : Finset (V × V), S.card ≤ t → m (insert e S) = m S)
    (S : Finset (V × V)) (N : List (V × V)) (hbudget : S.card + N.length ≤ t) :
    eval m (insert e S) N = eval m S N := by
  rw [← eval_insert]
  apply eval_congr
  intro U hU
  exact he U (hU.trans hbudget)

omit [Fintype V] in
theorem moment_insert_fixed (a b : V) (m : Finset (V × V) → ℝ)
    {e : Option V × Option V} (he : arcImage a b e = .fixed)
    (S : Finset (Option V × Option V)) :
    moment a b m (insert e S) = moment a b m S := by
  have hne : arcImage a b e ≠ .zero := by
    intro hz
    rw [he] at hz
    contradiction
  by_cases hS : allowed a b S
  · have hI := allowed_insert_iff a b e S |>.mpr ⟨hne,hS⟩
    rw [moment,if_pos hI,oldSet_insert_fixed a b he,moment,if_pos hS]
  · have hI : ¬ allowed a b (insert e S) := fun h =>
      hS (allowed_insert_iff a b e S |>.mp h).2
    rw [moment,if_neg hI,moment,if_neg hS]

omit [Fintype V] in
theorem moment_insert_zero (a b : V) (m : Finset (V × V) → ℝ)
    {e : Option V × Option V} (he : arcImage a b e = .zero)
    (S : Finset (Option V × Option V)) :
    moment a b m (insert e S) = 0 := by
  have hI : ¬ allowed a b (insert e S) := by
    intro h
    exact (allowed_insert_iff a b e S |>.mp h).1 he
  rw [moment,if_neg hI]

omit [Fintype V] in
theorem moment_insert_old (a b : V) (m : Finset (V × V) → ℝ)
    {e : Option V × Option V} {p : V × V} (he : arcImage a b e = .old p)
    (S : Finset (Option V × Option V)) :
    moment a b m (insert e S) =
      if allowed a b S then m (insert p (oldSet a b S)) else 0 := by
  have hne : arcImage a b e ≠ .zero := by
    intro hz
    rw [he] at hz
    contradiction
  by_cases hS : allowed a b S
  · have hI := allowed_insert_iff a b e S |>.mpr ⟨hne,hS⟩
    rw [moment,if_pos hI,oldSet_insert_old a b he,if_pos hS]
  · have hI : ¬ allowed a b (insert e S) := fun h =>
      hS (allowed_insert_iff a b e S |>.mp h).2
    rw [moment,if_neg hI,if_neg hS]

omit [Fintype V] in
private theorem eval_moment (a b : V) (m : Finset (V × V) → ℝ)
    (S : Finset (Option V × Option V)) (N : List (Option V × Option V)) :
    eval (moment a b m) S N =
      if allowed a b S then
        match oldNeg a b N with
        | none => 0
        | some K => eval m (oldSet a b S) K
      else 0 := by
  induction N generalizing S with
  | nil => simp [eval,moment,oldNeg]
  | cons e N ih =>
      simp only [eval]
      rw [ih,ih]
      by_cases hS : allowed a b S
      · rw [if_pos hS]
        cases he : arcImage a b e with
        | fixed =>
            have hne : arcImage a b e ≠ .zero := by
              intro hz
              rw [he] at hz
              contradiction
            have hI := allowed_insert_iff a b e S |>.mpr ⟨hne,hS⟩
            rw [if_pos hI,oldSet_insert_fixed a b he]
            simp [oldNeg,he]
        | zero =>
            have hI : ¬ allowed a b (insert e S) := by
              intro h
              exact (allowed_insert_iff a b e S |>.mp h).1 he
            rw [if_neg hI]
            cases hK : oldNeg a b N <;> simp [oldNeg,he,hS,hK]
        | old p =>
            have hne : arcImage a b e ≠ .zero := by
              intro hz
              rw [he] at hz
              contradiction
            have hI := allowed_insert_iff a b e S |>.mpr ⟨hne,hS⟩
            rw [if_pos hI,oldSet_insert_old a b he]
            cases hK : oldNeg a b N <;> simp [oldNeg,he,hK,eval,hS]
      · have hI : ¬ allowed a b (insert e S) := fun h =>
          hS (allowed_insert_iff a b e S |>.mp h).2
        rw [if_neg hS,if_neg hI,if_neg hS]
        simp

omit [Fintype V] in
private theorem oldNeg_length_le (a b : V) {N : List (Option V × Option V)}
    {K : List (V × V)} (hK : oldNeg a b N = some K) : K.length ≤ N.length := by
  induction N generalizing K with
  | nil => simp [oldNeg] at hK; simp [← hK]
  | cons e N ih =>
      cases he : arcImage a b e with
      | fixed => simp [oldNeg,he] at hK
      | zero =>
          cases hN : oldNeg a b N with
          | none => simp [oldNeg,he,hN] at hK
          | some L =>
              simp [oldNeg,he,hN] at hK
              subst K
              exact (ih hN).trans (Nat.le_succ _)
      | old p =>
          cases hN : oldNeg a b N with
          | none => simp [oldNeg,he,hN] at hK
          | some L =>
              simp [oldNeg,he,hN] at hK
              subst K
              simpa using Nat.succ_le_succ (ih hN)

private theorem signed_moment {t : ℕ} {m : Finset (V × V) → ℝ}
    (hm : Signed t m) {a b : V} (hab : a ≠ b) (hforced : m {(a,b)} = 1) :
    Signed t (moment a b m) := by
  have hfix : ∀ U : Finset (V × V), U.card ≤ t → m (insert (a,b) U) = m U :=
    fixed_of_one hm hforced
  refine ⟨?_,?_⟩
  · simp [moment,allowed,oldSet,hm.normalized]
  · intro S N hbudget
    rw [eval_moment]
    by_cases hS : allowed a b S
    · rw [if_pos hS]
      cases hK : oldNeg a b N with
      | none =>
          have hxzero :
              (fun u v => eval (moment a b m) (insert (u,v) S) N) = fun _ _ => 0 := by
            funext u v
            rw [eval_moment]
            cases he : arcImage a b (u,v) with
            | fixed =>
                have hne : arcImage a b (u,v) ≠ .zero := by
                  intro hz
                  rw [he] at hz
                  contradiction
                have hI := allowed_insert_iff a b (u,v) S |>.mpr ⟨hne,hS⟩
                rw [if_pos hI,hK]
            | zero =>
                have hI : ¬ allowed a b (insert (u,v) S) := by
                  intro h
                  exact (allowed_insert_iff a b (u,v) S |>.mp h).1 he
                rw [if_neg hI]
            | old p =>
                have hne : arcImage a b (u,v) ≠ .zero := by
                  intro hz
                  rw [he] at hz
                  contradiction
                have hI := allowed_insert_iff a b (u,v) S |>.mpr ⟨hne,hS⟩
                rw [if_pos hI,hK]
          rw [hxzero]
          simpa only using (feasible_zero (V := Option V))
      | some K =>
          have hsmall : (oldSet a b S).card + K.length ≤ t := by
            have hset := oldSet_card_le a b S
            have hlist := oldNeg_length_le a b hK
            omega
          let q := eval m (oldSet a b S) K
          let x : V → V → ℝ := fun u v => eval m (insert (u,v) (oldSet a b S)) K
          have hx : feasible q x := hm.tests _ _ hsmall
          have hxab : x a b = q := by
            dsimp only [x,q]
            exact eval_fixed hfix (oldSet a b S) K hsmall
          have hvalues :
              (fun u v => eval (moment a b m) (insert (u,v) S) N) =
                scaledMatrix q a b x := by
            funext u v
            rw [eval_moment]
            cases u with
            | none =>
                cases v with
                | none =>
                    have he : arcImage a b (none,none) = .zero := rfl
                    have hI : ¬ allowed a b (insert (none,none) S) := by
                      intro h
                      exact (allowed_insert_iff a b (none,none) S |>.mp h).1 he
                    rw [if_neg hI]
                    rfl
                | some v =>
                    by_cases hv : v = a ∨ v = b
                    · have he : arcImage a b (none,some v) = .fixed := by simp [arcImage,hv]
                      have hne : arcImage a b (none,some v) ≠ .zero := by
                        intro hz
                        rw [he] at hz
                        contradiction
                      have hI := allowed_insert_iff a b (none,some v) S |>.mpr ⟨hne,hS⟩
                      rw [if_pos hI,oldSet_insert_fixed a b he,hK]
                      simp [scaledMatrix,hv,q]
                    · have he : arcImage a b (none,some v) = .zero := by simp [arcImage,hv]
                      have hI : ¬ allowed a b (insert (none,some v) S) := by
                        intro h
                        exact (allowed_insert_iff a b (none,some v) S |>.mp h).1 he
                      rw [if_neg hI]
                      simp [scaledMatrix,hv]
            | some u =>
                cases v with
                | none =>
                    by_cases hu : u = a ∨ u = b
                    · have he : arcImage a b (some u,none) = .fixed := by simp [arcImage,hu]
                      have hne : arcImage a b (some u,none) ≠ .zero := by
                        intro hz
                        rw [he] at hz
                        contradiction
                      have hI := allowed_insert_iff a b (some u,none) S |>.mpr ⟨hne,hS⟩
                      rw [if_pos hI,oldSet_insert_fixed a b he,hK]
                      simp [scaledMatrix,hu,q]
                    · have he : arcImage a b (some u,none) = .zero := by simp [arcImage,hu]
                      have hI : ¬ allowed a b (insert (some u,none) S) := by
                        intro h
                        exact (allowed_insert_iff a b (some u,none) S |>.mp h).1 he
                      rw [if_neg hI]
                      simp [scaledMatrix,hu]
                | some v =>
                    by_cases huv : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
                    · have he : arcImage a b (some u,some v) = .zero := by simp [arcImage,huv]
                      have hI : ¬ allowed a b (insert (some u,some v) S) := by
                        intro h
                        exact (allowed_insert_iff a b (some u,some v) S |>.mp h).1 he
                      rw [if_neg hI]
                      simp [scaledMatrix,huv]
                    · have he : arcImage a b (some u,some v) = .old (u,v) := by
                        simp [arcImage,huv]
                      have hne : arcImage a b (some u,some v) ≠ .zero := by
                        intro hz
                        rw [he] at hz
                        contradiction
                      have hI := allowed_insert_iff a b (some u,some v) S |>.mpr ⟨hne,hS⟩
                      rw [if_pos hI,oldSet_insert_old a b he,hK]
                      simp [scaledMatrix,huv,x]
          rw [hvalues]
          simpa only [q] using scaledMatrix_feasible hab hx hxab
    · have hxzero :
          (fun u v => eval (moment a b m) (insert (u,v) S) N) = fun _ _ => 0 := by
        funext u v
        rw [eval_moment]
        have hI : ¬ allowed a b (insert (u,v) S) := fun h =>
          hS (allowed_insert_iff a b (u,v) S |>.mp h).2
        rw [if_neg hI]
      rw [if_neg hS,hxzero]
      exact feasible_zero

omit [Fintype V] in
/-- The projected subdivision moment is the stated matrix. -/
theorem moment_singleton {m : Finset (V × V) → ℝ} (hnorm : m ∅ = 1)
    {a b : V} (u v : Option V) :
    moment a b m {(u,v)} = matrix a b (fun i j => m {(i,j)}) u v := by
  cases u with
  | none =>
      cases v with
      | none => simp [moment,allowed,arcImage,matrix]
      | some v =>
          by_cases hv : v = a ∨ v = b <;>
            simp [moment,allowed,oldSet,arcImage,matrix,hv,hnorm]
  | some u =>
      cases v with
      | none =>
          by_cases hu : u = a ∨ u = b <;>
            simp [moment,allowed,oldSet,arcImage,matrix,hu,hnorm]
      | some v =>
          by_cases huv : (u = a ∧ v = b) ∨ (u = b ∧ v = a) <;>
            simp [moment,allowed,oldSet,arcImage,matrix,huv]

/-- Subdivision keeps the signed level and gives the stated projected matrix. -/
theorem exists_subdivision {t : ℕ} {m : Finset (V × V) → ℝ}
    (hm : Signed t m) {a b : V} (hab : a ≠ b) (hforced : m {(a,b)} = 1) :
    ∃ m' : Finset (Option V × Option V) → ℝ,
      Signed t m' ∧
      (fun u v => m' {(u,v)}) = matrix a b (fun u v => m {(u,v)}) ∧
      m' = moment a b m := by
  refine ⟨moment a b m,signed_moment hm hab hforced,?_,rfl⟩
  funext u v
  exact moment_singleton hm.normalized u v

#print axioms exists_subdivision

end

end SubdivideSA
