# Research assignments

At the start of each mathematical assignment, get its brief before a proof search.
From the repository root, run `uv run research/brief.py "assignment"`.
Replace `assignment` with a Lean file, a declaration or a mathematical question.
For the changed Lean files, use the command without an argument.

Read the open implication and the limits first.
Examine each applicable theorem and the assumptions of each counterexample.
Use `uv run research/brief.py find "terms"` for a full library search.
Use the [research guide](research/README.md) if the assignment has no question record.
Before publication, compare the statements in the [source notes](research/Literature.md).

Give each researcher on the same question the same brief.
Add the claim to prove or refute, with its quantifiers.
When a result changes the question, update its [record](research/questions.toml) and the proof guide.
For each major theorem, add a [test](research/test_brief.py) with an ordinary mathematical question.
Check that the brief gives the theorem, its closest obstruction and the open implication.
Identify the source as a Lean proof, a written argument, an exact certificate or an experiment.
If a construction fails, give the precise scope of the failure.
