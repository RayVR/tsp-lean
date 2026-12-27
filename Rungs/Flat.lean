import Rungs.Balance

/-!
# A cut which misses every selected edge
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}
    {O P : Finset E} {b : E → Bool} {f : City V → Bool}

def Flat (f : City V → Bool) (L : Slot → City V × City V) : Prop :=
  ∀ j, f (L j).1 = f (L j).2

def Level (f : City V → Bool) (x : V) : Prop :=
  ∀ i : 𝔽, f (x,i) = f (x,0)

omit [Fintype V] [DecidableEq V] in
theorem level_of_eq {x : V} (h : f (x,0) = f (x,1)) : Level f x := by
  intro i
  rcases (show ∀ z : 𝔽, z = 0 ∨ z = 1 by decide) i with h'|h' <;> simp [h',h]

omit [Fintype V] [DecidableEq V] in
theorem flat_square {p : V × V} {s : 𝔽} {o z a : Bool}
    (h : Flat f (square p s o z a)) (ha : o = true ∨ z = false ∨ a = false) :
    Level f p.1 ∧ Level f p.2 := by
  apply And.intro <;> apply level_of_eq
  all_goals
    have h₁ := h (false,false)
    have h₂ := h (false,true)
    have h₃ := h (true,false)
    have h₄ := h (true,true)
    rcases (show ∀ v : 𝔽, v = 0 ∨ v = 1 by decide) s with rfl|rfl <;>
      cases o <;> cases z <;> cases a <;>
      simp [square,loop,rail,rung,twice] at h₁ h₂ h₃ h₄ ha <;> simp_all

omit [Fintype V] [Fintype E] in
theorem flat_match (hm : Perfect g M)
    (hf : ∀ i, Flat f (rows g t M O P i (b i))) (x : V)
    (h : ∀ e ∈ M, x ∈ endsOf g e → e ∈ O ∨ e ∉ P ∨ b e = false) :
    Level f x := by
  obtain ⟨e,⟨he,he'⟩,_⟩ := hm x
  have ha := hf e
  rw [rows,if_pos he] at ha
  have hv := h e he (by simpa [endsOf,eq_comm] using he')
  obtain ⟨hl,hr⟩ := flat_square ha (by simpa using hv)
  rcases he' with h|h
  · exact h ▸ hl
  exact h ▸ hr

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem flat_link (e : E) {a : Bool} (hf : Flat f (rows g t M O P e a))
    (he : e ∉ O) (hl : Level f (g e).1) (hr : Level f (g e).2) :
    f ((g e).1,0) = f ((g e).2,0) := by
  have h := hf (false,false)
  by_cases hm : e ∈ M <;> simpa [rows,hm,he,square,single,rail,hl _,hr _] using h

omit [Fintype V] [DecidableEq V] in
theorem flat_all (hf : ∀ i, Flat f (rows g t M O P i (b i)))
    (hc : Connected g Oᶜ) (h : ∀ x, Level f x) :
    ∀ x y, f x = f y := by
  have hr := hc (fun x => f (x,0)) (fun e he => flat_link e (hf e) (mem_compl.mp he) (h _) (h _))
  rintro ⟨x,i⟩ ⟨y,j⟩
  exact (h x i).trans ((hr x y).trans (h y j).symm)

omit [Fintype E] in
theorem flat_rest {d : E} (hm : Perfect g M)
    (hf : ∀ i, i ≠ d → Flat f (rows g t M ∅ {d} i (b i)))
    (hu : UniformOn g (endsOf g d)ᶜ) :
    ∃ c : Bool, ∀ x ∉ endsOf g d, ∀ j, f (x,j) = c := by
  have hl (x : V) (hx : x ∈ (endsOf g d)ᶜ) : Level f x := by
    obtain ⟨i,⟨hi,hi'⟩,_⟩ := hm x
    have he : i ≠ d := by
      intro he
      subst i
      exact mem_compl.mp hx (by simpa [endsOf,eq_comm] using hi')
    have h := hf i he
    rw [rows,if_pos hi] at h
    obtain ⟨hl,hr⟩ := flat_square h (Or.inr (Or.inl (by simp [he])))
    exact hi'.elim (fun h' => h' ▸ hl) (fun h' => h' ▸ hr)
  have hr := hu (fun x => f (x,0)) (fun e he he' =>
    flat_link e (hf e (by
      rintro rfl
      exact mem_compl.mp he (by simp [endsOf]))) (by simp) (hl _ he) (hl _ he'))
  by_cases hs : ∃ x, x ∉ endsOf g d
  · obtain ⟨x,hx⟩ := hs
    refine ⟨f (x,0),fun y hy j => ?_⟩
    exact (hl y (mem_compl.mpr hy) j).trans (hr _ (mem_compl.mpr hy) _ (mem_compl.mpr hx))
  exact ⟨false,fun y hy => False.elim (hs ⟨y,hy⟩)⟩

#print axioms flat_rest
#print axioms flat_all

end
end RailBridge.Rungs
