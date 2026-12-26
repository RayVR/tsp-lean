import ResidueCount
import Mathlib.Algebra.BigOperators.Pi

/-!
# Two residues for a chain of partitions

Use one coordinate on alternate ranges of part counts.
At each scale only one correction for each part two scales earlier is necessary.
This gives the same bound at all levels of the chain.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset (V → V)} {h n : ℕ}

/-- A chain of partitions, each specified by a map to representatives. -/
def Nested (F : Finset (V → V)) :=
  ∀ p ∈ F, ∀ q ∈ F, Respects p q ∨ Respects q p

omit [Fintype V] [DecidableEq V] in
private theorem finest (hf : Nested F) (hne : F.Nonempty) :
    ∃ p ∈ F, ∀ g ∈ F, Respects g p := by
  classical
  induction F using Finset.induction_on with
  | empty => simp at hne
  | @insert p F hp ih =>
    have hr : Respects p p := (hf p (mem_insert_self _ _) p (mem_insert_self _ _)).elim id id
    by_cases he : F.Nonempty
    · obtain ⟨q,hq,h⟩ := ih (fun x hx y hy =>
        hf x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)) he
      rcases hf p (mem_insert_self _ _) q (mem_insert_of_mem hq) with ha|ha
      · refine ⟨q,mem_insert_of_mem hq,fun g hg => ?_⟩
        rcases mem_insert.mp hg with rfl|hg
        · exact ha
        exact h g hg
      refine ⟨p,mem_insert_self _ _,fun g hg => ?_⟩
      rcases mem_insert.mp hg with rfl|hg
      · exact hr
      exact (h g hg).trans ha
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨p,by simp,fun g hg => (mem_singleton.mp hg).symm ▸ hr⟩

private theorem representative [Nonempty V] (hf : Nested F) (hn : ∀ p ∈ F, count p ≤ n) :
    ∃ b : V → V, count b ≤ n + 1 ∧ ∀ g ∈ F, Respects g b := by
  by_cases he : F.Nonempty
  · obtain ⟨p,hp,h⟩ := finest hf he
    exact ⟨p,(hn p hp).trans (Nat.le_succ _),h⟩
  rw [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  exact ⟨fun _ => u,by simp [count,image_const,univ_nonempty],by simp⟩

private theorem count_pos [Nonempty V] (p : V → V) : 0 < count p :=
  card_pos.mpr (univ_nonempty.image p)

/-- At this level the number of turns is at most one plus 2/h per part. -/
def Controls (h : ℕ) (p : V → V) (d : V → ZMod (h*h)) : Prop :=
  perimeter p d ≤ h*h + 2 * count p * h

theorem Controls.bound {p g : V → V} {d : V → ZMod (h*h)}
    (hc : Controls h p d) (hh : 1 < h) (hg : Respects g p) (he : mass g d = 0) :
    h * (count g - 1) ≤ 2 * count p := by
  haveI : NeZero (h*h) := ⟨by positivity⟩
  have hl := (perimeter_mono hg d).trans hc
  rw [perimeter_zero he] at hl
  apply Nat.le_of_mul_le_mul_right _ (show 0 < h by omega)
  rw [show h * (count g - 1) * h = h*h * count g - h*h by
    rw [mul_right_comm,Nat.mul_sub_left_distrib,mul_one]]
  omega

private theorem new_control {p b z : V → V} {d : V → ZMod (h*h)}
    (hh : 1 < h) (hp : count p ≤ n) (hb : count b ≤ n / h / h + 1)
    (hz : Respects z p) (hs : n / h < count z) : Controls h z (renew p b d) := by
  haveI : NeZero (h*h) := ⟨by positivity⟩
  refine (renew_length hz b d).trans ?_
  have hq : h * h * (count b - 1) ≤ n := by
    rw [Nat.div_div_eq_div_mul] at hb
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < h*h)).mp (Nat.sub_le_iff_le_add.mpr hb)
  have hr : n < count z * h := lt_of_not_ge fun h' =>
    hs.not_le ((Nat.le_div_iff_mul_le (by omega : 0 < h)).mpr h')
  rw [Nat.mul_sub_left_distrib,mul_one] at hq
  rw [mul_assoc 2]
  omega

variable [Nonempty V]

private theorem scales (hh : 1 < h) (hf : Nested F) (hn : ∀ p ∈ F, count p ≤ n) :
    ∃ a b : V → ZMod (h*h), (∑ v, a v) = 0 ∧ (∑ v, b v) = 0 ∧
      (∀ p ∈ F, n / h < count p → Controls h p a) ∧
      (∀ p ∈ F, Controls h p a ∨ Controls h p b) := by
  classical
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases he : F.Nonempty
    · obtain ⟨p,hp,hp'⟩ := finest hf he
      have hn' : 0 < n := (count_pos p).trans_le (hn p hp)
      let S := F.filter (fun z => count z ≤ n / h)
      let T := S.filter (fun z => count z ≤ n / h / h)
      have hs : Nested S := fun x hx y hy => hf x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      have ht : Nested T := fun x hx y hy => hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      obtain ⟨a,d,ha,hd,htop,hall⟩ := ih (n / h) (Nat.div_lt_self hn' hh) hs
        (fun _ hx => (mem_filter.mp hx).2)
      obtain ⟨b,hb,hb'⟩ := representative (n := n / h / h) ht (fun _ hx => (mem_filter.mp hx).2)
      have hnew (z : V → V) (hz : z ∈ F) (hlarge : n / h < count z) :
          Controls h z (renew p b d) := new_control hh (hn p hp) hb (hp' z hz) hlarge
      refine ⟨renew p b d,a,(renew_total p b d).trans hd,ha,hnew,fun z hz => ?_⟩
      by_cases hbig : n / h < count z
      · exact Or.inl (hnew z hz hbig)
      have hzs : z ∈ S := mem_filter.mpr ⟨hz,le_of_not_gt hbig⟩
      by_cases hmid : n / h / h < count z
      · exact Or.inr (htop z hzs hmid)
      have hzt : z ∈ T := mem_filter.mpr ⟨hzs,le_of_not_gt hmid⟩
      rcases hall z hzs with hx|hx
      · exact Or.inr hx
      left
      unfold Controls perimeter
      rw [renew_mass p (hb' z hzt) d]
      exact hx
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨0,0,by simp⟩

abbrev Label (h : ℕ) := ZMod (h*h) × ZMod (h*h)

/-- One coordinate has small perimeter at each level. The choice can vary. -/
def ShortAt (h : ℕ) (p : V → V) (d : V → Label h) :=
  Controls h p (fun v => (d v).1) ∨ Controls h p (fun v => (d v).2)

omit [Nonempty V] in
theorem ShortAt.bound {p g : V → V} {d : V → Label h} (hc : ShortAt h p d)
    (hh : 1 < h) (hg : Respects g p) (he : mass g d = 0) :
    h * (count g - 1) ≤ 2 * count p := by
  rcases hc with h|h
  · apply h.bound hh hg
    funext v
    simpa only [mass,Prod.fst_sum,Pi.zero_apply] using congrArg Prod.fst (congrFun he v)
  apply h.bound hh hg
  funext v
  simpa only [mass,Prod.snd_sum,Pi.zero_apply] using congrArg Prod.snd (congrFun he v)

/-- One pair of residues controls the perimeters at all levels of a chain. -/
theorem nested_labels (hh : 1 < h) (hf : Nested F) :
    ∃ d : V → Label h, (∑ v, d v) = 0 ∧ ∀ p ∈ F, ShortAt h p d := by
  have hn (p : V → V) (_ : p ∈ F) : count p ≤ Fintype.card V := card_image_le
  obtain ⟨a,b,ha,hb,_,hc⟩ := scales hh hf hn
  refine ⟨fun v => (a v,b v),?_,hc⟩
  apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,ha,hb]

#print axioms ShortAt.bound
#print axioms nested_labels

end
end RailBridge.Residues
