import TerminalChains
import Mathlib.Data.Fintype.Prod

namespace TerminalChains

variable {V : Type} [DecidableEq V]

/-- Each terminal has a link to its copy on the opposite side. -/
def link (τ : V → V) (u : Bool × V) :=
  if τ u.2 = u.2 then (!u.1,u.2) else (u.1,τ u.2)

/-- The fixed links and the two matrices of local weights. -/
def combined (τ : V → V) (X : Bool → V → V → ℝ) (u v : Bool × V) : ℝ :=
  (if link τ u = v then 1 else 0) +
    (if u.1 = v.1 then X u.1 u.2 v.2 else 0)

end TerminalChains
