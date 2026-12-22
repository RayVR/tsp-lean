import FrameInside
import FrameCover
import FrameAverage
import PortAverageBits

/-!
# The connected two-color law

Local row systems supply the interior colors. A cubic frame joins the local
paths and gives the required law at each shared vertex.
-/

namespace RailBridge.Branch
open Finset Paired PairRank
noncomputable section

variable {B E I L : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E] [DecidableEq I]
    [Fintype L] [DecidableEq L]
    {d : B × Fin 3 ≃ E × Bool}
    {g : L → (Fin 3 ⊕ I) × (Fin 3 ⊕ I)} {arm : Fin 3 → Bool → L}

omit [Fintype B] [DecidableEq B] [Nonempty B] [Fintype L] [DecidableEq L] in
private theorem diff_xor (a b c : Bool) :
    diff (a ^^ c) (b ^^ c) = diff a b := by
  cases a <;> cases b <;> cases c <;> rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] [Fintype L] [DecidableEq L] in
private theorem paint_sep {s : Option E} {k : ℕ}
    (F : Frame d s k) (hd : Distinct d) (z : E → Bool)
    (y : B → Menu → L → Bool) (b : B) (l r : L) :
    sep (mass E k) (fun x => paint F z y x) (b,l) (b,r) =
      (differences (y b) l r : ℝ) / 12 := by
  rw [sep,rate]
  simp_rw [paint, diff_xor]
  rw [pick_average F hd (bias F z) b
    (fun m => diff (y b m l) (y b m r))]
  congr 1
  rw [differences, ← Finset.sum_boole]
  apply sum_congr rfl
  intro m _
  simp [diff]

theorem network_two_live (hd : Distinct d) (hc : ThreeCuts d)
    (h : Piece g arm) (he : ∀ i, Even (star g (.inr i)).card)
    (hflex : Flexible g arm) : TwoLive (network d g) := by
  intro S T hST hadj A D hm
  obtain ⟨k,⟨F⟩⟩ := frame_exists d hd hc (outer S)
  obtain ⟨a,y,hrows,hA,hD⟩ := inside_rows hflex hST hadj A D hm
  obtain ⟨u,v,hu,hv,huv⟩ := outside_sockets h A D hm
  let z : E → Bool := fun e => phase (u e) (v e)
  let b₀ : B := Classical.choice inferInstance
  have hport : ∀ b m j q, y b m (arm j q) = socketBit m j q :=
    fun b => (hrows b).port
  have hside (e : E) := side_law F z e (u e) (v e) (huv e) (by rfl)
  have hS : S ≠ .inr (b₀,a b₀) := by
    intro hEq
    apply (hrows b₀).next.1
    exact (localAt_iff b₀ S (a b₀)).2 hEq
  have hT : T ≠ .inr (b₀,a b₀) := by
    intro hEq
    apply (hrows b₀).next.2.1
    exact (localAt_iff b₀ T (a b₀)).2 hEq
  refine ⟨.inr (b₀,a b₀),hS,hT,Draw E k,inferInstance,
    mass E k,(fun x => paint F z y x),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    unfold mass
    positivity
  · exact mass_total F.pos
  · intro x
    exact paint_parity h F z hport (fun b => (hrows b).even) he
      (fun e x => (hside e).1 x) x
  · intro x c q
    exact paint_paths h F z hport (fun b => (hrows b).paths) x c q
  · intro x c
    rcases S with e | ⟨b,i⟩
    · obtain ⟨q,hq⟩ := (hside e).2.1 x c (by simp [outer])
      refine ⟨lead d arm e q,?_,?_⟩
      · rw [h.star_outside]
        exact mem_image_of_mem _ (mem_univ q)
      · change paint F z y x (lead d arm e q) = c
        rw [paint_arm F z hport]
        exact hq
    · let m := pick F (bias F z) b x
      obtain ⟨l,hl,hyl⟩ := (hrows b).first i
        ((localAt_iff b (.inr (b,i)) i).2 rfl) m
        (c ^^ F.sign x.1 b)
      refine ⟨(b,l),?_,?_⟩
      · rw [star_inside]
        exact mem_image_of_mem _ hl
      · change paint F z y x (b,l) = c
        dsimp only [paint]
        change (y b m l ^^ F.sign x.1 b) = c
        rw [hyl]
        simp
  · intro x c
    let m := pick F (bias F z) b₀ x
    obtain ⟨l,hl,hyl⟩ := (hrows b₀).next.2.2 m
      (c ^^ F.sign x.1 b₀)
    refine ⟨(b₀,l),?_,?_⟩
    · rw [star_inside]
      exact mem_image_of_mem _ hl
    · change paint F z y x (b₀,l) = c
      dsimp only [paint]
      change (y b₀ m l ^^ F.sign x.1 b₀) = c
      rw [hyl]
      simp
  · intro q
    rcases q with e | ⟨b,i⟩
    · rw [← hu e,← hv e]
      simpa only [sep,rate,paint_arm F z hport] using (hside e).2.2.2.1
    · rw [hA b i,hD b i,paint_sep F hd z y,
        (hrows b).exact i]
      norm_num
  · intro q l hl r hr
    rcases q with e | ⟨b,i⟩
    · rw [h.star_outside] at hl hr
      obtain ⟨p,_,rfl⟩ := mem_image.mp hl
      obtain ⟨q,_,rfl⟩ := mem_image.mp hr
      simpa only [sep,rate,paint_arm F z hport] using (hside e).2.2.2.2 p q
    · rw [star_inside] at hl hr
      obtain ⟨l₀,hl₀,hleq⟩ := mem_image.mp hl
      obtain ⟨r₀,hr₀,hreq⟩ := mem_image.mp hr
      rw [← hleq,← hreq]
      rw [paint_sep F hd z y]
      have hle := (hrows b).upper i l₀ hl₀ r₀ hr₀
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 12)]
      norm_num
      exact_mod_cast hle
  · intro x hEq l hl
    rcases T with e | ⟨b,i⟩
    · have hreserved : some e ≠ outer S := by
        intro hes
        rcases S with r | q
        · simp [outer] at hes
          exact hST (by rw [hes])
        · simp [outer] at hes
      have hEq' := hEq
      rw [← hu e,← hv e] at hEq'
      simp only [paint_arm F z hport] at hEq'
      have hall := (hside e).2.2.1 x hreserved hEq'
      rw [h.star_outside] at hl
      obtain ⟨q,_,rfl⟩ := mem_image.mp hl
      rw [← hu e]
      simp only [paint_arm F z hport]
      exact hall q
    · have hEq' := hEq
      rw [hA b i,hD b i] at hEq'
      have hyEq :
          y b (pick F (bias F z) b x) (A (.inr (b,i))).2 =
            y b (pick F (bias F z) b x) (D (.inr (b,i))).2 := by
        exact Bool.xor_left_inj.mp hEq'
      have hall := (hrows b).last i
        ((localAt_iff b (.inr (b,i)) i).2 rfl)
        (pick F (bias F z) b x) hyEq
      rw [star_inside] at hl
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hl
      rw [hA b i]
      simp only [paint]
      rw [hall r hr]

#print axioms network_two_live
end
end RailBridge.Branch
