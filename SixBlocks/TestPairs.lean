import SixBlocks.Choices

/-!
# A finite test for block choices

The two ports of the minority color specify one of fifteen pairs.
Degree parity uses the internal edges and the prescribed port ends.
Each assigned edge permits a path of decreasing height to one fixed city.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {W F : Type} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]
    {d : F → W × W} {t : Hub → W} {k : ℕ}

def request : Fin 15 → Hub × Hub :=
  ![((false,0),(false,1)), ((false,0),(false,2)), ((false,0),(true,0)),
    ((false,0),(true,1)), ((false,0),(true,2)), ((false,1),(false,2)),
    ((false,1),(true,0)), ((false,1),(true,1)), ((false,1),(true,2)),
    ((false,2),(true,0)), ((false,2),(true,1)), ((false,2),(true,2)),
    ((true,0),(true,1)), ((true,0),(true,2)), ((true,1),(true,2))]

def selectPair (i : Fin 15) (w : Hub) := decide (w = (request i).1 ∨ w = (request i).2)

private theorem selected (x : Hub → Bool) {b} (h : (color x b).card = 2) :
    ∃ i, ∀ c, color x c = color (selectPair i) (decide (c = b)) := by
  obtain ⟨u,v,hne,huv⟩ := card_eq_two.mp h
  have h : ∀ u v : Hub, u ≠ v → ∃ i, ∀ w, selectPair i w = decide (w = u ∨ w = v) := by
    decide +kernel
  obtain ⟨i,hi⟩ := h _ _ hne
  refine ⟨i,fun c => ?_⟩
  ext w
  have hw : x w = b ↔ w = u ∨ w = v := by
    simpa only [color,mem_filter,mem_univ,true_and,mem_insert,mem_singleton] using
      (show w ∈ color x b ↔ w ∈ ({u,v} : Finset Hub) by rw [huv])
  simp only [color,mem_filter,mem_univ,true_and,hi,← hw]
  exact (by decide : ∀ a b c : Bool, a = c ↔ decide (a = b) = decide (c = b)) _ _ _

def incidences (d : F → W × W) (t : Hub → W) (z : F → Bool) (x : Hub → Bool)
    (b : Bool) (v : W) : ℕ :=
  (∑ e ∈ color z b, ((if (d e).1 = v then 1 else 0) + (if (d e).2 = v then 1 else 0))) +
  ∑ w ∈ color x b, if t w = v then 1 else 0

omit [DecidableEq F] in
theorem evaluation (d : F → W × W) (t : Hub → W) (z : F → Bool) (x : Hub → Bool)
    (b : Bool) (q : W → ℕ) :
    (∑ v, incidences d t z x b v * q v) =
    (∑ e ∈ color z b, (q (d e).1 + q (d e).2)) + ∑ w ∈ color x b, q (t w) := by
  simp only [incidences,add_mul,sum_mul,ite_mul,zero_mul,one_mul,sum_add_distrib]
  rw [sum_comm,sum_comm (s := univ) (t := color z b),sum_comm (s := univ) (t := color x b)]
  simp

omit [DecidableEq F] in
theorem even_eval {z : F → Bool} {x : Hub → Bool} {b : Bool}
    (he : ∀ v, incidences d t z x b v % 2 = 0) (f : W → ZMod 2) :
    (∑ e ∈ color z b, (f (d e).1 + f (d e).2)) + (∑ w ∈ color x b, f (t w)) = 0 := by
  have h := congrArg (Nat.cast : ℕ → ZMod 2) (evaluation d t z x b fun v => (f v).val)
  push_cast at h
  simp only [ZMod.natCast_zmod_val] at h
  rw [← h]
  exact sum_eq_zero fun v _ => mul_eq_zero_of_left
    ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (Nat.dvd_of_mod_eq_zero (he v))) _

def descends (d : F → W × W) (z : F → Bool) (b : Bool) (e : F)
    (h : W → ℕ) (r : W) : Prop :=
  ∀ v, v ≠ r → ∃ a, (a = e ∨ z a = b) ∧
    ((d a).1 = v ∧ h (d a).2 < h v ∨ (d a).2 = v ∧ h (d a).1 < h v)

omit [Fintype W] in
theorem descends.connected {z : F → Bool} {b : Bool} {e : F} {h : W → ℕ} {r : W}
    (hh : descends d z b e h r) : Connected d (insert e (color z b)) := by
  intro f hf
  have he (v : W) : f v = f r := by
    induction v using (measure h).wf.induction with
    | h v ih =>
      by_cases hv : v = r
      · rw [hv]
      obtain ⟨a,ha,hstep⟩ := hh _ hv
      have hu := hf a (by simpa [color] using ha)
      rcases hstep with ⟨rfl,hm⟩|⟨rfl,hm⟩
      · exact hu.trans (ih _ hm)
      exact hu.symm.trans (ih _ hm)
  exact fun v w => (he v).trans (he w).symm

#print axioms even_eval
#print axioms descends.connected

/-- A test for one unordered pair. A table gives the local color,
one repair edge and two distance functions for each choice. -/
def checks (d : F → W × W) (t : Hub → W) (r : W) (i : Fin 15)
    (y : Fin k → F → Bool) (u : Fin k → F) (h : Fin k → Bool → W → ℕ) : Prop :=
  (∀ j l, u j = u l → j = l) ∧ ∀ j b,
    (∀ v, incidences d t (y j) (selectPair i) b v % 2 = 0) ∧
    descends d (y j) b (u j) (h j b) r

instance (d : F → W × W) (t : Hub → W) (r : W) (i : Fin 15)
    (y : Fin k → F → Bool) (u : Fin k → F) (h : Fin k → Bool → W → ℕ) :
    Decidable (checks d t r i y u h) := by
  unfold checks descends
  infer_instance

theorem choices_of_checks {r : W} {m : ℕ} {T : Fin m → Fin 3 → F}
    {y : Fin 15 → Fin k → F → Bool} {u : Fin 15 → Fin k → F}
    {h : Fin 15 → Fin k → Bool → W → ℕ}
    (hc : ∀ i, checks d t r i (y i) (u i) (h i))
    (hm : ∀ i j v, PathSubtour.Nonconstant (y i j ∘ T v)) : Choices d t k T := by
  rintro x ⟨b,hb⟩
  obtain ⟨i,hi⟩ := selected x hb
  let z (j) (e) := decide (y i j e = b)
  have hz j c : color (z j) c = color (y i j) (decide (c = b)) := by
    ext e
    simp only [color,mem_filter,mem_univ,true_and,z]
    exact (by decide : ∀ a b c : Bool, decide (a = b) = c ↔ a = decide (c = b)) _ _ _
  refine ⟨z,u i,fun _ _ => (hc i).1 _ _,fun j l => ?_,fun j c => ?_⟩
  · obtain ⟨v,w,hvw⟩ := hm i j l
    exact ⟨v,w,(by decide : ∀ a b c : Bool, a ≠ b → decide (a = c) ≠ decide (b = c)) _ _ b hvw⟩
  rw [hz,hi]
  have hp := (hc i).2 j (decide (c = b))
  exact ⟨even_eval hp.1,hp.2.connected⟩

#print axioms choices_of_checks

end
end RailBridge.SixBlock
