import FiveMarks.Directions
import BridgeExchange

/-!
# Select colors from binary linear equations

Associate one homogeneous equation to each edge.
If the equations force all potentials to be constant, they still
do so after a suitable choice of one basis direction per edge.
-/

namespace RailBridge.FiveMarks
open Finset

variable {V E : Type} {g : E → V × V} {T : Fin 3 → Vector}
    {a : E → Vector} {p : E → Fin 3}

def change (g : E → V × V) (f : V → Bool) (e : E) :=
  f (g e).1 ^^ f (g e).2

def across (g : E → V × V) (F : Fin 3 → V → Bool) (e : E) : Vector :=
  fun i => change g (F i) e

def FullRank (g : E → V × V) (a : E → Vector) : Prop :=
  ∀ F : Fin 3 → V → Bool, (∀ e, dot (a e) (across g F e) = false) →
    ∀ i u v, F i u = F i v

theorem change_zero {f : V → Bool} {e : E} :
    change g f e = false ↔ f (g e).1 = f (g e).2 :=
  (by decide : ∀ a b : Bool, (a ^^ b) = false ↔ a = b) _ _

theorem change_add (g : E → V × V) (x y : V → Bool) (e : E) :
    change g (fun v => x v ^^ y v) e = (change g x e ^^ change g y e) :=
  (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

private theorem dot_add : ∀ a b c : Vector,
    dot a (fun i => b i ^^ c i) = (dot a b ^^ dot a c) := by decide +kernel

variable [DecidableEq E]

/-- Without a given equation, all solutions with a nonzero difference
give the same difference on that edge. Keep a basis equation that
detects this difference. -/
theorem FullRank.select (h : FullRank g a) (hT : basis T) (e : E) :
    ∃ i, FullRank g (Function.update a e (T i)) := by
  by_contra hn
  have bad (i : Fin 3) : ∃ F : Fin 3 → V → Bool,
      (∀ d, d ≠ e → dot (a d) (across g F d) = false) ∧
      dot (T i) (across g F e) = false ∧ dot (a e) (across g F e) = true := by
    have hi : ¬FullRank g (Function.update a e (T i)) := fun ht => hn ⟨i,ht⟩
    unfold FullRank at hi
    push_neg at hi
    obtain ⟨F,hf,j,u,v,huv⟩ := hi
    refine ⟨F,fun d hd => by simpa [hd] using hf d,by simpa using hf e,?_⟩
    cases he : dot (a e) (across g F e)
    · refine (huv (h F ?_ j u v)).elim
      intro d
      by_cases hd : d = e
      · rwa [hd]
      simpa [hd] using hf d
    rfl
  obtain ⟨F,hf,_,he⟩ := bad 0
  have ht (i) : dot (T i) (across g F e) = false := by
    obtain ⟨G,hg,h₁,h₂⟩ := bad i
    let H (j : Fin 3) (v : V) := F j v ^^ G j v
    have hh (d) : dot (a d) (across g H d) = false := by
      have h' : across g H d = fun j => across g F d j ^^ across g G d j :=
        funext fun j => change_add g (F j) (G j) d
      rw [h',dot_add]
      by_cases hd : d = e
      · simp [hd,he,h₂]
      simp [hf _ hd,hg _ hd]
    have hx : across g F e = across g G e := by
      ext j
      exact (by decide : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d))
        _ _ _ _ (h H hh j (g e).1 (g e).2)
    rwa [hx]
  have hz := hT.1 _ ht
  simp [dot,hz] at he

/-- Use all basis directions on the selected set. Other equations
keep their initial directions. -/
theorem FullRank.select_set (h : FullRank g a) (hT : basis T) (S : Finset E) :
    ∃ b, FullRank g b ∧ (∀ e ∈ S, ∃ i, b e = T i) ∧ ∀ e ∉ S, b e = a e := by
  induction S using Finset.induction_on with
  | empty => exact ⟨a,h,by simp,by simp⟩
  | @insert e S _ ih =>
    obtain ⟨b,hb,hi,he⟩ := ih
    obtain ⟨i,h⟩ := hb.select hT e
    refine ⟨_,h,?_,?_⟩
    · intro f hf
      by_cases hx : f = e
      · subst f
        exact ⟨i,Function.update_self _ _ _⟩
      simpa [hx] using hi _ ((mem_insert.mp hf).resolve_left hx)
    intro f hf
    simp only [mem_insert,not_or] at hf
    simp [hf.1,he _ hf.2]

variable [Fintype E]

omit [DecidableEq E] in
theorem FullRank.connected (h : FullRank g (T ∘ p)) (hT : basis T) :
    ∀ i, Connected g (univ.filter fun e => p e = i) := by
  intro i f hf u v
  obtain ⟨d,hd⟩ := hT.2 i
  let F (j) (v : V) := d j && f v
  have he (e) : dot ((T ∘ p) e) (across g F e) = false := by
    have hh : across g F e = fun j => d j && change g f e := by
      ext j
      simp only [across,change,F]
      cases d j <;> simp
    rw [hh,Function.comp_apply]
    by_cases hp : p e = i
    · have := change_zero.mpr (hf e (mem_filter.mpr ⟨mem_univ _,hp⟩))
      simp [this,dot]
    cases change g f e
    · simp [dot]
    simpa [hp] using hd (p e)
  have hu : ∃ j, d j = true := by
    by_contra! hn
    have := hd i
    simp [dot,hn] at this
  obtain ⟨j,hj⟩ := hu
  simpa [F,hj] using h F he j u v

/-- Equations on the marked edges prescribe the labels. Each
other edge can take a label that gives connected classes. -/
theorem FullRank.extend (h : FullRank g a) (hT : basis T)
    {M : Finset E} {z : E → Fin 3} (hz : ∀ e ∈ M, a e = T (z e)) :
    ∃ q : E → Fin 3, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧ ∀ e ∈ M, q e = z e := by
  obtain ⟨b,hb,hi,he⟩ := h.select_set hT Mᶜ
  have step (e) : ∃ i, T i = b e ∧ (e ∈ M → i = z e) := by
    by_cases hm : e ∈ M
    · exact ⟨z e,(hz e hm).symm.trans (he e (by simp [hm])).symm,fun _ => rfl⟩
    obtain ⟨i,hh⟩ := hi e (mem_compl.mpr hm)
    exact ⟨i,hh.symm,fun h => (hm h).elim⟩
  choose q hq h using step
  have eq : b = T ∘ q := funext fun e => (hq e).symm
  rw [eq] at hb
  exact ⟨q,hb.connected hT,h⟩

#print axioms FullRank.extend

end RailBridge.FiveMarks
