import Rungs.Opened
import Rungs.Ports

/-!
# The rungs and the three rail choices
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}
    {O P : Finset E} {b : E → Bool} {f : City V → Bool}

def pins (g : E → V × V) (e : E) (p : Pin) : City V :=
  (if p.1 then (g e).2 else (g e).1,p.2)

def state (M : Finset E) (e : E) (a : Bool) : Use :=
  if e ∈ M then none else some (bit a)

def Collected (g : E → V × V) (M P : Finset E) (b : E → Bool) (x : V → Bool) : Prop :=
  ∀ e ∈ M, x (g e).1 = (!b e) ∧ x (g e).2 = decide (b e ≠ decide (e ∈ P))

omit [Fintype E] [Fintype V] in
theorem collect (hl : ∀ e, (g e).1 ≠ (g e).2) (hm : Perfect g M) (P : Finset E)
    (b : E → Bool) : ∃ x, Collected g M P b x := by
  choose m hm' using fun v => (hm v).exists
  let x (v : V) := if (g (m v)).1 = v then !b (m v) else decide (b (m v) ≠ decide (m v ∈ P))
  refine ⟨x,fun e he => ?_⟩
  have h₁ : m (g e).1 = e := (hm _).unique (hm' _) ⟨he,Or.inl rfl⟩
  have h₂ : m (g e).2 = e := (hm _).unique (hm' _) ⟨he,Or.inr rfl⟩
  simp [x,h₁,h₂,hl e]

def localSum {A : Type} [AddCommMonoid A] (g : E → V × V) (M P : Finset E)
    (c : V → A) (e : E) (a : Bool) :=
  if e ∈ M then ((if a = decide (e ∈ P) then 0 else c (g e).2) +
    if a then 0 else c (g e).1) else 0

omit [DecidableEq V] in
theorem Collected.sum {x : V → Bool} (hx : Collected g M P b x)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hm : Perfect g M)
    {A : Type} [AddCommMonoid A] (c : V → A) :
    (∑ u, if x u then c u else 0) = ∑ e, localSum g M P c e (b e) := by
  rw [← hm.sum hl (fun u => if x u then c u else 0),← sum_add_sum_compl M (fun e =>
    localSum g M P c e (b e)),← sum_coe_sort M (fun e => localSum g M P c e (b e))]
  rw [sum_eq_zero (s := Mᶜ) (fun i hi => by simp [localSum,mem_compl.mp hi]),add_zero]
  apply sum_congr rfl
  intro e _
  obtain ⟨h₁,h₂⟩ := hx e e.property
  cases he : b e <;> simp [localSum,e.property,h₁,h₂,he,add_comm]

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem local_parity (q : City V → 𝔽) (e : E) (a : Bool) :
    localSum g M P (diff q) e a +
      boundarySum (pins g e) (t e) (state M e a) q =
      parity q (rows g t M ∅ P e a) := by
  rw [boundary_tracks]
  by_cases h : e ∈ M
  · simp only [rows,h,if_true,square_sum,localSum,state]
    congr 1
    simp [layers,active,track,pins,diff]
    rw [← both (t e) (fun j => q ((g e).2,j))]
    abel
  simp [localSum,rows,h,state,single_sum,pins,active,track]

omit [DecidableEq V] in
theorem Collected.parity {x : V → Bool} (hx : Collected g M P b x)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hm : Perfect g M)
    (hp : ∀ q, (∑ e, Rungs.parity q (rows g t M ∅ P e (b e))) = 0)
    (q : City V → 𝔽) : edgeSum rung x q +
      (∑ e, boundarySum (pins g e) (t e) (state M e (b e)) q) = 0 := by
  change (∑ v, if x v then diff q v else 0) + _ = _
  rw [hx.sum hl hm,← sum_add_distrib]
  simp_rw [local_parity]
  exact hp q

#print axioms collect
#print axioms Collected.parity

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem Collected.flat {x : V → Bool} (hx : Collected g M P b x)
    (hr : fixedOn rung x f) (e : E) (ht : joined (pins g e) (t e) (state M e (b e)) f) :
    Flat f (rows g t M ∅ P e (b e)) := by
  by_cases he : e ∈ M
  · obtain ⟨h₁,h₂⟩ := hx e he
    have h (i : 𝔽) : f ((g e).1,i) = f ((g e).2,i+t e) :=
      ht i (by simp [state,he,active])
    rw [rows,if_pos he]
    rintro ⟨_|_,_|_⟩
    · simpa [square,rail] using h 0
    · simpa [square,rail] using h 1
    · cases ha : b e
      · exact hr _ (by rw [h₁,ha]; rfl)
      rfl
    by_cases hz : b e = decide (e ∈ P)
    · simp [square,hz,loop]
    have h' := hr _ (h₂.trans (decide_eq_true hz))
    simpa [square,hz] using h'
  rw [rows,if_neg he]
  rintro ⟨_|_,_|_⟩
  · exact ht (bit (b e)) (by simp [active,state,he])
  all_goals rfl

theorem Collected.realizes {x : V → Bool} (hx : Collected g M P b x)
    (hg : Core g) (hm : Perfect g M) (hs : Safe g M ∅ P)
    {d : Option E}
    (hd : ∀ i ∈ M, some i = d → UniformOn g (endsOf g i)ᶜ ∧ P ⊆ {i})
    (hp : ∀ q, (∑ e, Rungs.parity q (rows g t M ∅ P e (b e))) = 0) :
    Realizes rung (pins g) t d x (fun e => state M e (b e)) := by
  refine ⟨hx.parity hg.loopless hm hp,?_⟩
  intro f hr ht
  cases d with
  | none =>
    exact connected_rows hg hm (by simpa using hg.connected) hs hp
      (fun i => hx.flat hr i (ht i (by simp)))
  | some i =>
    have hf (e) (he : e ≠ i) := hx.flat hr e (ht e (by simp [he]))
    by_cases hi : i ∈ M
    · obtain ⟨hu,hP⟩ := hd i hi rfl
      obtain ⟨h₁,h₂⟩ := hx i hi
      apply open_matched hg hm hi hu hP hp hf
      · intro h
        exact hr _ (by rw [h₁,h]; rfl)
      intro h
      exact hr _ (h₂.trans (decide_eq_true h))
    exact open_single hg hm hi hs hp hf

#print axioms Collected.realizes

end
end RailBridge.Rungs
