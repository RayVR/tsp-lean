import TourAmplification.Start
import TourAmplification.Joint

/-!
# A sharp joint bound for one closed walk and one open walk

The bound applies to real edge capacities with no degree equations.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section


variable {V E : Type} [Fintype E] {g : E → V × V}
    {x w : E → ℝ} {s t : V} {d : ℕ} {L A B : ℝ}

private theorem pair_cuts
    (hc : ∀ f, Nonconstant f → (if f s = f t then 2 else 1) ≤ mass g x f)
    (f : V → Bool) (hf : Nonconstant f) (z : Bool) :
    2 * sideMass (fun i : Bool => if i then t else s) (fun _ => 1/2) f z ≤ mass g x f := by
  refine le_trans ?_ (hc f hf)
  simp only [sideMass,Fintype.sum_bool,ite_true,Bool.false_eq_true,if_false]
  cases hs : f s <;> cases ht : f t <;> cases z <;> norm_num

private theorem pair_lower
    (hA : ∀ m, Spans g m → Ends g m s t 0 → A ≤ price w m)
    (hB : ∀ m, Spans g m → Ends g m s t 1 → B ≤ price w m)
    (i : Bool) (m : E → ℕ) (hm : Spans g m) (he : Ends g m s (if i then t else s) 1) :
    (if i then B else A) ≤ price w m := by
  cases i
  · exact hA m hm (fun f => by simpa using he f)
  exact hB m hm he

variable [Fintype V]

/-- The same connected set can start both walks. Each unit saved on
that set saves two units in the bound. -/
theorem pair_with_start (hg : Data d g x w L)
    (hc : ∀ f, Nonconstant f → (if f s = f t then 2 else 1) ≤ mass g x f)
    (hA : ∀ m, Spans g m → Ends g m s t 0 → A ≤ price w m)
    (hB : ∀ m, Spans g m → Ends g m s t 1 → B ≤ price w m)
    {b : E → ℕ} (hb : Spans g b) : A + B ≤ 2 * price w b + L := by
  have h := with_start (A := fun i : Bool => if i then B else A) false
    hg.distinct hg.pos hg.cost (fun _ => by norm_num) (by norm_num [Fintype.sum_bool])
    (pair_cuts hc) hb (pair_lower hA hB)
  simp [Fintype.sum_bool,hg.value] at h
  linarith

theorem pair_bound (hg : Data d g x w L)
    (hc : ∀ f, Nonconstant f → (if f s = f t then 2 else 1) ≤ mass g x f)
    (hA : ∀ m, Spans g m → Ends g m s t 0 → A ≤ price w m)
    (hB : ∀ m, Spans g m → Ends g m s t 1 → B ≤ price w m) :
    A + B ≤ 3 * L := by
  have h := destination_walks (A := fun i : Bool => if i then B else A) false
    hg.distinct hg.pos hg.cost (fun _ => by norm_num) (by norm_num [Fintype.sum_bool])
    (pair_cuts hc) (pair_lower hA hB)
  simp [Fintype.sum_bool,hg.value] at h
  linarith

/-- A closed walk and a walk from the first terminal to the second
have total cost at most three times the fractional cost. -/
theorem Data.pair (hg : Data d g x w L)
    (hc : ∀ f, Nonconstant f → (if f s = f t then 2 else 1) ≤ mass g x f) :
    ∃ m n, Spans g m ∧ Ends g m s t 0 ∧ Spans g n ∧ Ends g n s t 1 ∧
      price w m + price w n ≤ 3*L := by
  obtain ⟨A,ha,hA,ha'⟩ := price_floor (3*L) hg.cost (fun m => Spans g m ∧ Ends g m s t 0)
  obtain ⟨B,hb,hB,hb'⟩ := price_floor (3*L) hg.cost (fun m => Spans g m ∧ Ends g m s t 1)
  have h := pair_bound hg hc (fun m u v => hA m ⟨u,v⟩) (fun m u v => hB m ⟨u,v⟩)
  obtain ⟨m,hm,hpm⟩ := ha' (by linarith)
  obtain ⟨n,hn,hpn⟩ := hb' (by linarith)
  exact ⟨m,n,hm.1,hm.2,hn.1,hn.2,by rwa [hpm,hpn]⟩

#print axioms Data.pair
#print axioms pair_with_start

end
end TourAmplification
