import FiveBridgeCut
import ActiveBridge
import FiveWalk

/-!
# Paid bridges on a pentagon network

Each doubled rail offers a bridge between the active rails at its ends.
Each triple has the bridge and the two switches at those sites.
-/

namespace CircuitSwitch
open Finset RailBridge

variable {I E : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {q : (I × Fin 5) ≃ (E × Bool)} {M : Finset E}

theorem Marked.bridges (hm : Marked q M)
    (hs : Simple (fun z => (q.symm z).1))
    (h5 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      5 ≤ boundary (fun e => ((q.symm (e,false)).1,(q.symm (e,true)).1)) f)
    (w : I × Fin 5 → ℝ) :
    ∃ d F, Connected (tags q) (sides d ∪ F) ∧
      (∑ z ∈ sides d, w z) + 2 * (∑ z ∈ F, w z) ≤
        ∑ i, bridgeCharge (fun k => w (i,k)) 0 := by
  let m : I → ↥M := fun i => ⟨(q (i,0)).1, (hm i 0).mpr rfl⟩
  let site (e : ↥M) (b : Bool) := (q.symm (e.val,b)).1
  have hs0 (e : ↥M) (b : Bool) : q (site e b,0) = (e.val,b) := by
    obtain ⟨i,hi⟩ := hm.site e.val b e.prop
    have hh : site e b = i := by unfold site; rw [← hi,Equiv.symm_apply_apply]
    rwa [hh]
  have hsite (e : ↥M) (b : Bool) : m (site e b) = e :=
    Subtype.ext (congrArg Prod.fst (hs0 e b))
  have hcard (e : ↥M) : (univ.filter fun i => m i = e).card = 2 := by
    have him : (univ.filter fun i => m i = e) = univ.image (site e) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h
        subst e
        exact ⟨(q (i,0)).2, by simp [site,m]⟩
      · rintro ⟨b,rfl⟩
        exact hsite e b
    rw [him, card_image_of_injective, card_univ, Fintype.card_bool]
    intro b b' hb
    have h := hs0 e b
    rw [hb,hs0] at h
    exact (congrArg Prod.snd h).symm
  let u := fun i => adjacent_port (fun k => w (i,k))
  obtain ⟨B,d,hd,hprice⟩ := active_bridge (active q) u
    (fun e : ↥M => (site e false,site e true)) m hcard hm.parity
    (fun g hg he => hm.bridge_cut hs h5 g hg he u)
    (fun i => price (fun k => w (i,k)) 0) (fun i => fee (fun k => w (i,k)) 0)
  let T := univ.filter fun i => m i ∈ B
  have hconn (g : E → Bool) (hp : ∀ i, Pairs (d i) (g ∘ active q i))
      (ht : ∀ i ∈ T, g (q (i,0)).1 = g (active q i (u i))) :
      ∀ i j k l, g (active q i k) = g (active q j l) := by
    apply hd g hp
    intro e he
    have hh (b : Bool) : g e.val = g (active q (site e b) (u (site e b))) := by
      have ht' := ht (site e b) (mem_filter.mpr ⟨mem_univ _, by rwa [hsite]⟩)
      rwa [hs0] at ht'
    exact (hh false).symm.trans (hh true)
  obtain ⟨F,hF,hc⟩ := hm.attach (d := d) w T hconn
  exact ⟨d,F,hF,hc.trans hprice⟩

#print axioms Marked.bridges

end CircuitSwitch
