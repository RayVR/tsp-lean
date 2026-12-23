import SearchLaw.Groups

namespace RailBridge.Paired
open Finset Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def Touch (g : E → V × V) (u v : V) : Prop :=
  u ≠ v ∧ (star g u ∩ star g v).Nonempty

omit [Fintype V] in
theorem Touch.symm {g : E → V × V} {u v : V} (h : Touch g u v) : Touch g v u := by
  exact ⟨h.1.symm, by simpa [inter_comm] using h.2⟩

omit [Fintype V] in
theorem Touch.ends {g : E → V × V} (e : E)
    (hne : (g e).1 ≠ (g e).2) : Touch g (g e).1 (g e).2 := by
  refine ⟨hne,e,mem_inter.mpr ⟨?_,?_⟩⟩ <;> simp [star,hne,hne.symm]

end RailBridge.Paired
