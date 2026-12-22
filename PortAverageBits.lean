import FrameAverage
import FramePorts

/-!
# Shared edge colors

The edge bit cancels from each color difference. The matching schedule and
the second coin give the selected socket pair separation two thirds.
-/

namespace RailBridge.Branch
open Finset
noncomputable section

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq E]
  {d : B × Fin 3 ≃ E × Bool} {s : Option E} {k : ℕ}

omit [Fintype B] in
private theorem side_even (F : Frame d s k) (z : E → Bool) (x : Draw E k) (e : E) :
    Even (∑ a : Socket, (sideBit F z x e a).toNat) := by
  rcases x with ⟨i, q, r⟩
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sideBit]
  by_cases he : e ∈ F.M i
  · simp only [he, ↓reduceIte]
    cases F.sign i (d.symm (e, false)).1 <;>
      cases F.sign i (d.symm (e, true)).1 <;> decide
  · simp only [he, ↓reduceIte]
    by_cases hse : some e = s
    · simp only [hse, ↓reduceIte]
      cases r e <;> cases q <;> decide
    · simp only [hse, ↓reduceIte]
      cases r e <;> cases z e <;> decide

omit [Fintype B] in
private theorem side_special (F : Frame d s k) (z : E → Bool) (x : Draw E k)
    (e : E) (hse : some e = s) (c : Bool) : ∃ a, sideBit F z x e a = c := by
  rcases x with ⟨i, q, r⟩
  by_cases he : e ∈ F.M i
  · have hne := F.equal i e he
    rw [hse] at hne
    simp only [ne_eq, not_true_eq_false, iff_false] at hne
    by_cases hc : F.sign i (cable d e).1 = c
    · refine ⟨(false, false), ?_⟩
      simpa [sideBit, he, cable] using hc
    · have hc' : F.sign i (cable d e).2 = c := by
        cases hs₀ : F.sign i (cable d e).1 <;>
          cases hs₁ : F.sign i (cable d e).2 <;> cases c <;> simp_all
      refine ⟨(true, false), ?_⟩
      simpa [sideBit, he, cable] using hc'
  · refine ⟨(false, r e ^^ c), ?_⟩
    have hx : (r e ^^ (r e ^^ c)) = c := by cases r e <;> cases c <;> decide
    simp [sideBit, he, hx]

omit [Fintype B] in
private theorem side_other (F : Frame d s k) (z : E → Bool) (e : E)
    (u v : Socket) (hne : u ≠ v) (hz : z e = phase u v) (hse : some e ≠ s)
    (x : Draw E k) (huv : sideBit F z x e u = sideBit F z x e v) :
    ∀ a, sideBit F z x e a = sideBit F z x e u := by
  rcases x with ⟨i, q, r⟩
  by_cases he : e ∈ F.M i
  · have heq : F.sign i (cable d e).1 = F.sign i (cable d e).2 :=
      (F.equal i e he).2 hse
    intro a
    rcases a with ⟨a₁, a₂⟩
    rcases u with ⟨u₁, u₂⟩
    cases a₁ <;> cases u₁ <;> simp_all [sideBit, he, cable]
  · rcases u with ⟨u₁, u₂⟩
    rcases v with ⟨v₁, v₂⟩
    cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;>
      simp_all [sideBit, he, phase]

omit [Fintype B] in
private theorem unmatched_count (F : Frame d s k) (e : E) :
    (univ.filter fun i => e ∉ F.M i).card = 2 * k := by
  have hdis : Disjoint (univ.filter fun i => e ∈ F.M i)
      (univ.filter fun i => e ∉ F.M i) := by
    simp only [disjoint_left, mem_filter, mem_univ, true_and]
    exact fun _ h h' => h' h
  have hall : (univ.filter fun i => e ∈ F.M i) ∪
      (univ.filter fun i => e ∉ F.M i) = univ := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · exact fun _ => trivial
    · exact fun _ => Classical.em _
  have hcard := card_union_of_disjoint hdis
  rw [hall, F.count e, card_univ, Fintype.card_fin] at hcard
  omega

omit [Fintype B] in
private theorem split_sum (F : Frame d s k) (e : E) (a b : ℝ) :
    (∑ i : Fin (3*k), if e ∈ F.M i then a else b) = k * a + 2 * k * b := by
  rw [sum_ite]
  simp only [sum_const, nsmul_eq_mul, F.count e, unmatched_count F e]
  norm_num

omit [Fintype B] in
private theorem marked_coin_sum (F : Frame d s k) (z : E → Bool) (e : E)
    (u v : Socket) (hne : u ≠ v) (hz : z e = phase u v) (i : Fin (3*k)) :
    let g := fun q : Bool => RailBridge.Paired.diff
      (sideBit F z (i, q, fun _ => false) e u)
      (sideBit F z (i, q, fun _ => false) e v)
    g false + g true =
      if some e = s then
        if u.1 = v.1 then (if e ∈ F.M i then 0 else 2)
        else (if e ∈ F.M i then 2 else 1)
      else if e ∈ F.M i then 0 else 2 := by
  dsimp only
  by_cases he : e ∈ F.M i
  · have hsign := F.equal i e he
    by_cases hse : some e = s
    · rw [hse] at hsign
      simp only [ne_eq, not_true_eq_false, iff_false] at hsign
      have hsign' := Ne.symm hsign
      rcases u with ⟨u₁, u₂⟩
      rcases v with ⟨v₁, v₂⟩
      cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;>
        simp_all [sideBit, cable, RailBridge.Paired.diff] <;> norm_num
    · have heq := hsign.mpr hse
      rcases u with ⟨u₁, u₂⟩
      rcases v with ⟨v₁, v₂⟩
      cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;>
        simp_all [sideBit, cable, RailBridge.Paired.diff]
  · rcases u with ⟨u₁, u₂⟩
    rcases v with ⟨v₁, v₂⟩
    by_cases hse : some e = s
    · cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;>
        simp_all [sideBit, phase, RailBridge.Paired.diff] <;> norm_num
    · cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;>
        simp_all [sideBit, phase, RailBridge.Paired.diff] <;> norm_num

omit [Fintype B] in
private theorem coin_sum_le (F : Frame d s k) (z : E → Bool) (e : E)
    (a b : Socket) (i : Fin (3*k)) :
    let g := fun q : Bool => RailBridge.Paired.diff
      (sideBit F z (i, q, fun _ => false) e a)
      (sideBit F z (i, q, fun _ => false) e b)
    g false + g true ≤
      if some e = s then
        if a.1 = b.1 then (if e ∈ F.M i then 0 else 2)
        else (if e ∈ F.M i then 2 else 1)
      else if e ∈ F.M i then 0 else 2 := by
  dsimp only
  by_cases he : e ∈ F.M i
  · have hsign := F.equal i e he
    by_cases hse : some e = s
    · rw [hse] at hsign
      simp only [ne_eq, not_true_eq_false, iff_false] at hsign
      have hsign' := Ne.symm hsign
      rcases a with ⟨a₁, a₂⟩
      rcases b with ⟨b₁, b₂⟩
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
        simp_all [sideBit, cable, RailBridge.Paired.diff] <;> norm_num
    · have heq := hsign.mpr hse
      rcases a with ⟨a₁, a₂⟩
      rcases b with ⟨b₁, b₂⟩
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
        simp_all [sideBit, cable, RailBridge.Paired.diff]
  · rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    by_cases hse : some e = s
    · cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
        simp_all [sideBit, RailBridge.Paired.diff] <;> norm_num
    · cases hz : z e <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
        simp_all [sideBit, RailBridge.Paired.diff] <;> norm_num

omit [Fintype B] in
private theorem side_sep_average (F : Frame d s k) (z : E → Bool) (e : E)
    (a b : Socket) :
    RailBridge.Paired.sep (mass E k) (fun x a => sideBit F z x e a) a b =
      (∑ i : Fin (3*k),
        (RailBridge.Paired.diff
            (sideBit F z (i, false, fun _ => false) e a)
            (sideBit F z (i, false, fun _ => false) e b) +
          RailBridge.Paired.diff
            (sideBit F z (i, true, fun _ => false) e a)
            (sideBit F z (i, true, fun _ => false) e b))) / (6*(k:ℝ)) := by
  let g := fun i (q : Bool) => RailBridge.Paired.diff
    (sideBit F z (i, q, fun _ => false) e a)
    (sideBit F z (i, q, fun _ => false) e b)
  rw [RailBridge.Paired.sep, RailBridge.Paired.rate]
  calc
    (∑ x : Draw E k, mass E k x *
        RailBridge.Paired.diff (sideBit F z x e a) (sideBit F z x e b)) =
        ∑ x : Draw E k, mass E k x * g x.1 x.2.1 := by
          apply sum_congr rfl
          rintro ⟨i, q, r⟩ _
          congr 1
          dsimp only [g]
          rcases a with ⟨a₁, a₂⟩
          rcases b with ⟨b₁, b₂⟩
          by_cases he : e ∈ F.M i
          · simp only [sideBit, he, ↓reduceIte]
          · by_cases hse : some e = s
            · cases q <;> cases r e <;> cases a₁ <;> cases a₂ <;>
                cases b₁ <;> cases b₂ <;>
                simp_all [sideBit, RailBridge.Paired.diff]
            · cases hz : z e <;> cases r e <;> cases a₁ <;> cases a₂ <;>
                cases b₁ <;> cases b₂ <;>
                simp_all [sideBit, RailBridge.Paired.diff]
    _ = (∑ i : Fin (3*k), (g i false + g i true)) / (6*(k:ℝ)) :=
      coin_average F.pos g
    _ = _ := rfl

omit [Fintype B] in
private theorem marked_sep (F : Frame d s k) (z : E → Bool) (e : E)
    (u v : Socket) (hne : u ≠ v) (hz : z e = phase u v) :
    RailBridge.Paired.sep (mass E k) (fun x a => sideBit F z x e a) u v = 2/3 := by
  rw [side_sep_average F z e u v]
  have hsum : (∑ i : Fin (3*k),
      (RailBridge.Paired.diff
          (sideBit F z (i, false, fun _ => false) e u)
          (sideBit F z (i, false, fun _ => false) e v) +
        RailBridge.Paired.diff
          (sideBit F z (i, true, fun _ => false) e u)
          (sideBit F z (i, true, fun _ => false) e v))) = 4 * (k : ℝ) := by
    by_cases hse : some e = s
    · by_cases huv : u.1 = v.1
      · calc
          _ = ∑ i : Fin (3*k), if e ∈ F.M i then 0 else 2 := by
            apply sum_congr rfl
            intro i _
            simpa [hse, huv] using marked_coin_sum F z e u v hne hz i
          _ = (k : ℝ) * 0 + 2 * k * 2 := split_sum F e 0 2
          _ = 4 * (k : ℝ) := by ring
      · calc
          _ = ∑ i : Fin (3*k), if e ∈ F.M i then 2 else 1 := by
            apply sum_congr rfl
            intro i _
            simpa [hse, huv] using marked_coin_sum F z e u v hne hz i
          _ = (k : ℝ) * 2 + 2 * k * 1 := split_sum F e 2 1
          _ = 4 * (k : ℝ) := by ring
    · calc
        _ = ∑ i : Fin (3*k), if e ∈ F.M i then 0 else 2 := by
          apply sum_congr rfl
          intro i _
          simpa [hse] using marked_coin_sum F z e u v hne hz i
        _ = (k : ℝ) * 0 + 2 * k * 2 := split_sum F e 0 2
        _ = 4 * (k : ℝ) := by ring
  rw [hsum]
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt F.pos)
  field_simp
  ring

omit [Fintype B] in
private theorem sep_le (F : Frame d s k) (z : E → Bool) (e : E) (a b : Socket) :
    RailBridge.Paired.sep (mass E k) (fun x a => sideBit F z x e a) a b ≤ 2/3 := by
  rw [side_sep_average F z e a b]
  have hk : (0 : ℝ) < k := by exact_mod_cast F.pos
  rw [div_le_iff₀ (mul_pos (by norm_num) hk)]
  calc
    (∑ i : Fin (3*k),
      (RailBridge.Paired.diff
          (sideBit F z (i, false, fun _ => false) e a)
          (sideBit F z (i, false, fun _ => false) e b) +
        RailBridge.Paired.diff
          (sideBit F z (i, true, fun _ => false) e a)
          (sideBit F z (i, true, fun _ => false) e b))) ≤
        ∑ i : Fin (3*k),
          if some e = s then
            if a.1 = b.1 then (if e ∈ F.M i then 0 else 2)
            else (if e ∈ F.M i then 2 else 1)
          else if e ∈ F.M i then 0 else 2 := by
            apply sum_le_sum
            intro i _
            exact coin_sum_le F z e a b i
    _ = 4 * (k : ℝ) := by
      by_cases hse : some e = s
      · by_cases hab : a.1 = b.1
        · simp only [hse, ↓reduceIte, hab]
          rw [split_sum F e 0 2]
          ring
        · simp only [hse, ↓reduceIte, hab]
          rw [split_sum F e 2 1]
          ring
      · simp only [hse, ↓reduceIte]
        rw [split_sum F e 0 2]
        ring
    _ = (2/3:ℝ) * (6*k) := by ring

omit [Fintype B] in
/-- The four sockets satisfy the shared edge color law. -/
theorem side_law (F : Frame d s k) (z : E → Bool) (e : E) (u v : Socket)
    (hne : u ≠ v) (hz : z e = phase u v) :
    let f := fun x => sideBit F z x e
    (∀ x, Even (∑ a : Socket, (f x a).toNat)) ∧
      (∀ x c, some e = s → ∃ a, f x a = c) ∧
      (∀ x, some e ≠ s → f x u = f x v → ∀ a, f x a = f x u) ∧
      (RailBridge.Paired.sep (mass E k) f u v = 2/3) ∧
      (∀ a b, RailBridge.Paired.sep (mass E k) f a b ≤ 2/3) := by
  dsimp only
  refine ⟨fun x => side_even F z x e, ?_, ?_, marked_sep F z e u v hne hz, ?_⟩
  · exact fun x c hse => side_special F z x e hse c
  · exact fun x hse huv => side_other F z e u v hne hz hse x huv
  · exact sep_le F z e

#print axioms side_law

end
end RailBridge.Branch
