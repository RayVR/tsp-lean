# Start a mathematical assignment

Run one command from the repository root. Use a file, a declaration or a question.

```sh
uv run research/brief.py FreeStarPairs.lean
uv run research/brief.py free_repair_tests
uv run research/brief.py "one admissible orientation for each half integral point"
uv run research/brief.py FractionalCuts.Packed.walk_budget
```

The brief gives the goal, the known result, the open implication and a test that could change the answer.
It gives related obstructions, their assumptions and the conclusions that remain possible.
The command also shows recent changes to the source files.
Before publication, compare the hypotheses in the [source notes](Literature.md).

With no argument, the command uses changed and new Lean files.
On a clean checkout it shows the questions.
A named question and the proofs in its record have a brief before the first Lean build.

## Coordinate work on one claim

Give each researcher the same brief. Add one claim with its quantifiers.
For example, use [one triangle and one other odd cycle](../TwoOddCycles.md).
The unit edges give a perfect matching of cost zero.
For each symmetric metric, can a tour cost at most two thirds of the total cost of the cycle edges?

- For an upper bound, use a different tour for each metric if necessary.
- For a counterexample, give one metric and a strict lower bound for all tours.
- For a proof on the contracted graph, an edge can have more than one use.
- For a review, identify each step that needs a connected even subset without repeats.
  This restriction can imply the [full connected parity-cut condition](../OrientationTest.lean).

Add the result to [the mathematical records](questions.toml).
Update the proof guide when the scope of a theorem or a counterexample changes.

## Search the library

```sh
uv run research/brief.py index
uv run research/brief.py find free_repair_tests
uv run research/brief.py find "graphic rank repair"
uv run research/brief.py graph "metric four thirds"
```

The first index build runs Lake and reads the Lean environment.
The `find` command builds a missing or obsolete index.
A registered module without a direct record also starts this build.
The briefs for named questions remain available during proof development.

For a declaration, `find` gives the elaborated type, dependencies and uses.
Each reference has a category for a proof, a definition value or a type.
For example, the proofs of `free_star_pairs` and `isolated_repair` use `free_repair_tests`.
One selects independent tests. The other finds one label for all changes when no nonzero change keeps the repair.

For other terms, the search uses mathematical vocabulary, word stems, adjacent phrases and techniques.
The brief can also identify a guide section by its heading or a set of words unique to the section.
The index reads Markdown files at the root and in each direct subdirectory with a `README.md`.
The search can connect a file to a question through a proof or a section of a guide.
An indirect link shows a possible place to read. It gives no mathematical implication.

For example, use `uv run research/brief.py ChainIdentity.lean`.
The cut identity leads through `ChainCuts.lean` to `SharpCliqueTrees.lean`.
The brief explains how clique chains give a lower bound on the metric strength of the inequalities.

Use [type search](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Find.html) for a pattern with holes.
For example, run this command after the proof build.

```sh
printf '%s\n' 'import TspLean' 'import Mathlib.Tactic.Find' \
  '#find HalfCuts.FirstClosure (FractionalCuts.used _)' | lake env lean --stdin
```

### Definitions and lemmas

| Need | Starting point |
| --- | --- |
| Tours and path costs | [`TSPRealTours.IsTour` and `pathCost`](../RealTourExchange.lean) |
| An edge table for a tour | [`TourHull.points` and `mem_of_tour`](../TourHull.lean) |
| The cost of a cut or vertex potentials | [`CutObjectives.objective_delta` and `objective_potential`](../CutObjectives.lean) |
| Changes of color on a path | [`PathSubtour.listCut`](../PathSubtour.lean) |
| A multigraph boundary and its components | [`RailBridge.Uniform.border` and `clusters`](../EvenComponents.lean) |
| Half-integral cuts and their slack | [`HalfCuts.Feasible` and `slack`](../HalfCuts.lean) |
| Distances from a multiset of splits | [`HalfCuts.lengthSum` and `halfDist`](../SplitPrices.lean) |
| Vertex incidence in a quartic multigraph | [`CycleMidpoint.star_iff`](../CycleMidpoint/Blocks.lean) |

For completed results, use [the results by question](../Results.md).
For failures and their scope, use [the counterexamples](../ProofAttempts.md).

### Mathematical relations

The graph uses the direction in this table. Run `uv run research/brief.py graph` for all relations.

| Relation | Meaning of A → B |
| --- | --- |
| Proves | The Lean declaration A proves result B with the given hypotheses. |
| Reduces to | A proof of B would prove A. This gives no converse. |
| Generalizes | B follows from A for some fixed parameters or stronger hypotheses. |
| Refutes | A contradicts implication B with the assumptions in its record. |
| Uses the same technique | The proofs share a method. No implication follows from this relation. |

The records identify Lean results, written arguments, exact computations and experiments.
A proposed next test is a research question. It has no status as a theorem.

## Examine the sources

The index belongs to one checkout. The command compares the contents of the Lean sources, guides, records, build inputs and index programs.
It ignores an obsolete index.
If only the guides or records change, the next index build uses the same Lean data.
The command replaces the index only if the sources stay the same during the build.

The brief groups commits by source. The groups cover local history, the last fetch and other worktrees.
The comparison uses local Git references. It does not fetch, switch checkouts or combine proof environments.
For a path in a different worktree, the command reports which checkout supplies the proofs.

For each worktree revision outside the local history, the command examines the committed changes to Markdown files.
A new heading can match a phrase from the question. A new section can also cite a proof file.
The brief shows the file and line at that revision. Local edits in the other worktree can change the line number.

Changes in a shared guide can apply to other questions. Examine the cited section before use.

The [Lean extractor](Extract.lean) reads each module in the Lake roots.
Three programs define `main`. The extractor uses a different import group for each of these programs.

Each declaration with a source position has a name, file, location, type, binders, conclusion and available documentation.
The text uses the Lean display of the elaborated type. A proof argument can appear as `⋯`.
Private declarations keep their qualified names.
The index keeps the raw constant names and links project declarations with source locations.
It does not count tactic calls as proof dependencies.

The local database is `.lake/research.sqlite`. Direct SQL reads the snapshot at the last build.
Run the index command first after a source change.

```sh
sqlite3 -readonly .lake/research.sqlite \
  "SELECT brief FROM contexts WHERE path='FreeStarPairs.lean';"
sqlite3 -readonly .lake/research.sqlite \
  "SELECT caller, source FROM dependencies
   WHERE callee='RailBridge.Paired.free_repair_tests' AND part='proof';"
```

The `reading` table gives paths to the guides. It first looks for a documented application of the file.
If no application has a guide, the search uses references in each direction.
A proof or value reference has length one. An import has length two.
The search ignores the import list in `TspLean.lean`.

The `sections` table includes all headings of the [counterexample guide](../ProofAttempts.md).
Some sections have no obstruction record.

## Maintain a record

Use the statement as the subject of a question.
Give its goal, known result, missing implication, next test and guide section.
Include three to five declarations and a proof with the same technique.
Use each full Lean name and its source file.
With a current index, a declaration query gives the statement first.
Without an index, a recorded declaration still selects its question.
An unknown qualified name cannot select a question by its individual words.

For each major theorem, add a query in ordinary mathematical language to the [tests](test_brief.py).
Make sure that the same brief gives the theorem, the most relevant obstruction and the missing implication.
Use a positive statement of each target in the graph. Keep the negation if a proof excludes a family.

For an obstruction, give the implication, status, assumptions, witness, failure, remaining scope, techniques and source.
Include the theorem name when Lean proves the exclusion.
The index build checks the recorded Lean names, files, question links and guide sections.
For a literature comparison, add links to the applicable Lean files in [the source notes](Literature.md).
The brief includes the sections that cite its proofs.

```sh
uv run research/brief.py index
uv run --isolated --with-requirements research/brief.py python research/test_brief.py
```
