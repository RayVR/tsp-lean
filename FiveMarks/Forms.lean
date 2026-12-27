import FiveMarks.Binary

/-!
# Linear functions of two marked differences

Delete the marks from one connected class and keep the other
edges fixed. If two marked differences determine all differences,
each difference is a binary linear function of the two.
-/

namespace RailBridge.FiveMarks
open Finset

variable {V E : Type} {g : E → V × V} {D : Finset E} {a b : E}

def fixed (g : E → V × V) (D : Finset E) (f : V → Bool) :=
  ∀ e ∈ D, change g f e = false

private theorem one {t : (V → Bool) → Bool}
    (ht : ∀ f u, t (fun v => f v ^^ u v) = (t f ^^ t u))
    (h : ∀ f, fixed g D f → change g f a = false → t f = false) :
    ∃ r : Bool, ∀ f, fixed g D f → t f = (r && change g f a) := by
  by_cases he : ∃ f, fixed g D f ∧ change g f a = true
  · obtain ⟨f,hf,h₁⟩ := he
    refine ⟨t f,?_⟩
    intro u hu
    cases hv : change g u a
    · simp [h u hu hv]
    have hw : fixed g D (fun v => f v ^^ u v) := by
      intro e he
      rw [change_add,hf _ he,hu _ he]
      rfl
    have hz := h _ hw (by rw [change_add,h₁,hv]; rfl)
    rw [ht] at hz
    exact (by decide : ∀ a b : Bool, (a ^^ b) = false → b = (a && true)) _ _ hz
  refine ⟨false,fun u hu => ?_⟩
  have hv : change g u a = false := Bool.eq_false_iff.mpr (fun t => he ⟨u,hu,t⟩)
  simp [h u hu hv]

theorem one_form (h : ∀ f, fixed g D f → change g f a = false → ∀ e, change g f e = false)
    (e : E) : ∃ r : Bool, ∀ f, fixed g D f → change g f e = (r && change g f a) :=
  one (t := fun f => change g f e) (fun f u => change_add g f u e) (fun f hf hx => h f hf hx e)

variable [DecidableEq E]

theorem two_forms (h : ∀ f, fixed g D f → change g f a = false →
    change g f b = false → ∀ e, change g f e = false) (e : E) :
    ∃ r s : Bool, ∀ f, fixed g D f →
      change g f e = ((r && change g f a) ^^ (s && change g f b)) := by
  have hh (f) (hf : fixed g (insert b D) f) (ha : change g f a = false) :=
    h f (fun d hd => hf d (mem_insert_of_mem hd)) ha (hf b (mem_insert_self _ _))
  obtain ⟨r,hr⟩ := one_form hh e
  let t (f) := change g f e ^^ (r && change g f a)
  have ht (f u) : t (fun v => f v ^^ u v) = (t f ^^ t u) := by
    unfold t
    rw [change_add,change_add]
    exact (by decide : ∀ a b c d r : Bool,
      ((a ^^ b) ^^ (r && (c ^^ d))) = ((a ^^ (r && c)) ^^ (b ^^ (r && d)))) _ _ _ _ _
  have hz (f) (hf : fixed g D f) (hb : change g f b = false) : t f = false := by
    have hu : fixed g (insert b D) f := by
      intro d hd
      rcases mem_insert.mp hd with rfl|hd
      · exact hb
      exact hf d hd
    simp [t,hr f hu]
  obtain ⟨s,hs⟩ := one ht hz
  refine ⟨r,s,fun f hf => ?_⟩
  exact (by decide : ∀ a b c : Bool, (a ^^ b) = c → a = (b ^^ c)) _ _ _ (hs f hf)

#print axioms two_forms

end RailBridge.FiveMarks
