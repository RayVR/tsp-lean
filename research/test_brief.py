"""Compare the research briefs with the current Lean index."""

import io
import json
import sqlite3
import sys
import tempfile
import unittest
from contextlib import closing, redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

import brief
import library


class ResearchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.db = sqlite3.connect(library.INDEX.resolve().as_uri() + "?mode=ro", uri=True)
        cls.addClassCleanup(cls.db.close)

    def test_snapshot(self):
        modules, _, digest = library.sources()
        self.assertEqual(self.db.execute("SELECT lean,digest FROM snapshot").fetchone(), digest)
        contexts = self.db.execute("SELECT path,brief FROM contexts").fetchall()
        self.assertCountEqual((p for p, _ in contexts), (m.replace(".", "/") + ".lean" for m in modules))
        self.assertTrue(all(b for _, b in contexts))
        self.assertEqual(self.db.execute("PRAGMA quick_check").fetchone(), ("ok",))

    def test_reverse_references(self):
        name = "RailBridge.Paired.free_repair_tests"
        callers = self.db.execute(
            "SELECT caller FROM dependencies WHERE callee=? AND part='proof'", (name,)
        )
        self.assertTrue(
            {"RailBridge.Paired.free_star_pairs", "RailBridge.Paired.isolated_repair"}
            <= {row[0] for row in callers}
        )
        line, binders, conclusion, statement = self.db.execute(
            "SELECT line,binders,conclusion,statement FROM declarations WHERE name=?", (name,)
        ).fetchone()
        self.assertGreater(line, 0)
        self.assertTrue(json.loads(binders))
        self.assertIn("finrank", conclusion)
        self.assertIn("∀", statement)
        self.assertEqual(
            self.db.execute(
                "SELECT count(DISTINCT path) FROM declarations WHERE name='main'"
            ).fetchone(),
            (3,),
        )

    def test_star_pairs(self):
        title, body = self.db.execute(
            "SELECT title,brief FROM contexts WHERE path='FreeStarPairs.lean'"
        ).fetchone()
        for subject in ("FreeStarPairs.lean", "free_star_pairs", "RailBridge.Paired.free_repair_tests"):
            self.assertEqual(brief.choose(self.db, subject, True)[0], title)
        for text in (
            "free_star_pairs",
            "free_repair_tests",
            "isolated_repair",
            "root_outside",
            "comparison_parity",
            "Two distant comparisons",
            "Next test",
        ):
            self.assertIn(text, body)
        with redirect_stdout(io.StringIO()) as output:
            brief.module_context(self.db, "FreeStarPairs.lean", title)
        self.assertIn("isolated_repair", output.getvalue())

    def test_guide_path(self):
        path, via, ref = self.db.execute(
            "SELECT path,via,ref FROM contexts WHERE path!=via AND title IS NOT NULL LIMIT 1"
        ).fetchone()
        self.assertTrue(via.startswith(path + " → "))
        self.assertIsNotNone(
            self.db.execute(
                "SELECT 1 FROM mentions WHERE path=? AND ref=?", (via.split(" → ")[-1], ref)
            ).fetchone()
        )

    def test_relations(self):
        types = {row[0] for row in self.db.execute("SELECT DISTINCT relation FROM relations")}
        self.assertEqual(
            types, {"proves", "reduces to", "generalizes", "refutes", "uses the same technique"}
        )
        reductions = set(self.db.execute("SELECT subject,object FROM relations WHERE relation='reduces to'"))
        metric = "Metric four thirds"
        exclusion = "Exclusion of persistent hierarchy gaps"
        self.assertIn((metric, "Triple projections and tour membership"), reductions)
        self.assertIn((metric, exclusion), reductions)
        self.assertIn((exclusion, metric), reductions)
        paths = "Open paths on square orders"
        self.assertIn((metric, paths), reductions)
        self.assertIn((paths, metric), reductions)
        self.assertIn(("Half-integral four thirds", "Tours for integral triples"), reductions)
        half = "Half-integral four thirds"
        cycles = "Metric bound on two odd cycles"
        orientation = "One orientation on two odd cycles"
        parity = "Connected parity cuts"
        cheaper = "Cheaper color on one Euler circuit"
        quotas = "Exact quotas at all ports"
        for a, b in ((half, cycles), (orientation, parity), (half, cheaper), (parity, quotas)):
            self.assertIn((a, b), reductions)
            self.assertIn((b, a), reductions)
        self.assertIn((cheaper, quotas), reductions)
        self.assertNotIn((quotas, cheaper), reductions)
        self.assertIn((half, orientation), reductions)
        self.assertNotIn((orientation, half), reductions)
        trees = "Spanning trees and parity correction"
        self.assertIn((half, trees), reductions)
        self.assertNotIn((trees, half), reductions)
        mean = "Mean of opposite projections"
        self.assertIn((cycles, mean), reductions)
        self.assertIn((mean, "Tour mixtures for arbitrary cap cycles"), reductions)
        self.assertNotIn((mean, half), reductions)
        covers = "Two cycle double covers"
        tours = "Fixed tours and matching covers"
        self.assertIn((covers, tours), reductions)
        self.assertIn((tours, covers), reductions)
        for (claim,) in self.db.execute("SELECT claim FROM obstructions"):
            title, _ = brief.choose(self.db, claim, True)
            with self.subTest(claim=claim):
                self.assertIsNotNone(
                    self.db.execute(
                        "SELECT 1 FROM relations WHERE title=? AND relation='refutes' AND object=?",
                        (title, claim),
                    ).fetchone()
                )
        self.assertIsNone(
            self.db.execute(
                "SELECT theorem FROM obstructions WHERE claim='Fixed edge frequencies preserve the repair budget'"
            ).fetchone()[0]
        )

    def test_publication_checks(self):
        for (ref,) in self.db.execute(
            "SELECT ref FROM sections WHERE ref LIKE 'research/Literature.md#%' AND parent IS NOT NULL"
        ):
            self.assertIsNotNone(
                self.db.execute("SELECT 1 FROM questions WHERE instr(brief,?)>0", (ref,)).fetchone(), ref
            )
        self.assertEqual(
            self.db.execute(
                """SELECT path FROM mentions WHERE ref LIKE 'research/Literature.md#%'
               EXCEPT SELECT path FROM modules"""
            ).fetchall(),
            [],
        )

    def test_assignment_without_a_current_index(self):
        with tempfile.TemporaryDirectory() as folder:
            index = Path(folder) / "old.sqlite"
            with closing(sqlite3.connect(index)) as db:
                db.executescript(
                    "CREATE TABLE snapshot(lean,digest); INSERT INTO snapshot VALUES ('x','y');"
                )
            with (
                patch.object(library, "INDEX", index),
                patch.object(sys, "argv", ["brief.py", "FreeStarPairs.lean"]),
                redirect_stdout(io.StringIO()) as output,
                redirect_stderr(io.StringIO()) as errors,
            ):
                brief.main()
            self.assertIn("previous index does not apply", errors.getvalue())
            self.assertIn("Source records only", output.getvalue())
            self.assertIn("isolated_repair", output.getvalue())

    def test_changed_files_share_the_same_brief(self):
        changed = "FreeStarPairs.lean\0RepairFreedom.lean\0"
        with (
            patch.object(sys, "argv", ["brief.py"]),
            patch.object(brief.subprocess, "check_output", side_effect=[changed, "ForkQuota.lean\0"]),
            patch.object(brief, "recent"),
            redirect_stdout(io.StringIO()) as output,
        ):
            brief.main()
        self.assertEqual(output.getvalue().count("# Binary changes with a fixed repair"), 1)
        self.assertIn("# One comparison after removal", output.getvalue())

    def test_exact_declaration_first(self):
        for name in (
            "FractionalCuts.half_integral_projection",
            "FractionalCuts.Packed.walk_budget",
            "FractionalCuts.directed_integral",
        ):
            title, basis = brief.choose(self.db, name, True)
            self.assertEqual(title, "Half-integral four thirds")
            with patch.object(brief, "recent"), redirect_stdout(io.StringIO()) as output:
                brief.show(self.db, "brief", name, True, title, basis)
            body = output.getvalue()
            self.assertTrue(body.startswith(f"theorem {name} ("), body[:120])
            self.assertIn("Used by", body)
            self.assertIn("# Half-integral four thirds", body)
            self.assertEqual(brief.choose(self.db, name, False)[0], None if basis else title)

    def test_mathematical_discovery(self):
        queries = [
            (
                "formal statement of the general 4/3 conjecture for all symmetric metrics",
                "SymmetricLimits.FourThirdsBound",
                "Fixed arm proportions",
                "Bound the sum of the minimum closed cost",
            ),
            (
                "formal definition of the half integral four thirds conjecture",
                "SymmetricLimits.HalfIntegralBound",
                "Three tours suffice",
                "Prove the joint walk cost bound",
            ),
            (
                "repeated shifts in one cyclic group for four thirds",
                "SymmetricLimits.four_thirds_iff_shifts",
                "A homomorphism supplies",
                "The classes must have",
            ),
            (
                "half integral transport between equal classes of residues",
                "SymmetricLimits.half_integral_iff_shifts",
                "A homomorphism supplies",
                "The classes must have",
            ),
            (
                "all cities collinear in a Euclidean unit distance graph",
                "SymmetricLimits.four_thirds_iff_plane",
                "A homomorphism supplies",
                "The classes must have",
            ),
            (
                "half integral TSP on collinear marks with transit points in the plane",
                "SymmetricLimits.half_integral_iff_plane",
                "A homomorphism supplies",
                "The classes must have",
            ),
            (
                "signed digits preserve maximum norm on one cyclic group",
                "RailBridge.Digits.encode_isometry",
                "A homomorphism supplies",
                "The classes must have",
            ),
            (
                "plane unit steps double cyclic graph distances between marked points",
                "RailBridge.UnitPlane.base_distance",
                "A homomorphism supplies",
                "The classes must have",
            ),
            (
                "cyclic labels and integer heights on unit distance pairs",
                "SymmetricLimits.four_thirds_iff_labels",
                "Fractional labels preserve",
                "One common labeling",
            ),
            (
                "half integral projection to cyclic labels for the height drop",
                "SymmetricLimits.half_integral_iff_labels",
                "Fractional labels preserve",
                "One common labeling",
            ),
            (
                "maximum height drop equals minimum assignment price on the lattice",
                "RailBridge.Layers.optimal_heights",
                "Fractional labels preserve",
                "One common labeling",
            ),
            (
                "fractional assignment with one common labeling for all cities",
                "SymmetricLimits.four_thirds_iff_cyclic",
                "Fractional labels preserve",
                "One common labeling",
            ),
            (
                "half integral TSP via a doubly stochastic matrix with cyclic labels",
                "SymmetricLimits.half_integral_iff_cyclic",
                "Fractional labels preserve",
                "One common labeling",
            ),
            (
                "partial assignment with distinct ends and no short directed cycles",
                "SymmetricLimits.four_thirds_iff_assignment",
                "Opening arbitrary short cycles",
                "The assignment must earn",
            ),
            (
                "half integral local matching with distinct starts and a minimum cycle length",
                "SymmetricLimits.half_integral_iff_assignment",
                "Opening arbitrary short cycles",
                "The assignment must earn",
            ),
            (
                "open walks can cover neighborhoods with a fee for each walk",
                "SymmetricLimits.four_thirds_iff_net",
                "Opening arbitrary short cycles",
                "The assignment must earn",
            ),
            (
                "half integral neighborhood covers with long edges in an induced matching",
                "SymmetricLimits.half_integral_iff_net",
                "Opening arbitrary short cycles",
                "The assignment must earn",
            ),
            (
                "price of opening cycles in a partial assignment",
                "RailBridge.Layers.LocalAssignment.paths",
                "Opening arbitrary short cycles",
                "The assignment must earn",
            ),
            (
                "integer box embedding with open walks that can overlap",
                "SymmetricLimits.four_thirds_iff_box",
                "Unit translations dominate",
                "The integral cover",
            ),
            (
                "half integral four thirds on integer points in the maximum norm",
                "SymmetricLimits.half_integral_iff_box",
                "Unit translations dominate",
                "The integral cover",
            ),
            (
                "translated copies in a grid of slowly growing dimension",
                "RailBridge.Layers.GridTest.base_tour",
                "Unit translations dominate",
                "The integral cover",
            ),
            (
                "projection to any subset of cities that keeps the denominator",
                "FractionalCuts.subtour_on_subset",
                "One hub price pays",
                "A tour after deletion",
            ),
            (
                "subdivision of one unit of weight after deletion of a city",
                "FractionalCuts.exists_subdivision",
                "One hub price pays",
                "A tour after deletion",
            ),
            (
                "full exchange of the common weight of two disjoint edges",
                "FractionalCuts.full_exchange",
                "A free hub can combine",
                "A tour after deletion",
            ),
            (
                "zero cost insertion of a city on shortest paths through one optimum",
                "FractionalCuts.free_insertion_iff",
                "One hub price pays",
                "A tour after deletion",
            ),
            (
                "star or triangle for insertion at a unique optimum",
                "FractionalCuts.unique_insertion_iff",
                "A free hub can combine",
                "A tour after deletion",
            ),
            (
                "common endpoint for free insertion at a unique half integral optimum",
                "FractionalCuts.star_insertion_iff",
                "A free hub can combine",
                "A tour after deletion",
            ),
            (
                "support distances at a unique optimum under metric extension",
                "FractionalCuts.support_isometry",
                "A free hub can combine",
                "A tour after deletion",
            ),
            (
                "same optimum for each new city in a metric extension",
                "FractionalCuts.embedding_star",
                "A free hub can combine",
                "A tour after deletion",
            ),
            (
                "general four thirds with parity joins for prescribed terminal classes",
                "SymmetricLimits.four_thirds_iff_class_joins",
                "Individual minimum parity joins",
                "The joins must share",
            ),
            (
                "half integral bound on a disconnected union of parity joins",
                "SymmetricLimits.half_integral_iff_class_joins",
                "Individual minimum parity joins",
                "The joins must share",
            ),
            (
                "project a disconnected union of joins to a tour",
                "RailBridge.SharedJoins.projected_tour",
                "Individual minimum parity joins",
                "The joins must share",
            ),
            (
                "component labels orthogonal to each prescribed terminal class",
                "RailBridge.SharedJoins.within_of_space",
                "Individual minimum parity joins",
                "The joins must share",
            ),
            (
                "a weighted flag for the cheapest compatible partial tours",
                "RailBridge.Interface.optimal_flag",
                "Local pair laws always give a global law",
                "Bound the sum of the adjusted",
            ),
            (
                "choose crossing probabilities jointly with actions under fixed state marginals",
                "RailBridge.ShorePrice.all_boundary_prices",
                "Local pair laws always give a global law",
                "Bound the sum of the adjusted",
            ),
            (
                "binary linear form for compatibility of both colors after root deletion",
                "RailBridge.ShorePrice.valid_iff_pairing",
                "Local pair laws always give a global law",
                "Bound the sum of the adjusted",
            ),
            (
                "use the same filtration for all states on the cut",
                "RailBridge.ShorePrice.flag_prices",
                "Local pair laws always give a global law",
                "Bound the sum of the adjusted",
            ),
            (
                "dual prices detect infeasible bilinear couplings of partial tours",
                "RailBridge.Interface.pays_iff_flag",
                "Local pair laws always give a global law",
                "Bound the sum of the adjusted",
            ),
            (
                "optimal state prices for compatible actions under prescribed marginals",
                "RailBridge.Interface.optimal_prices",
                "Local pair laws always give a global law",
                "Bound the sum of the adjusted",
            ),
            (
                "two split prices on a clean six edge cut",
                "RailBridge.ShorePrice.six_prices",
                "Separate split prices suffice",
                "Pay for the coupling",
            ),
            (
                "one price on six ports if the root has another color",
                "RailBridge.ShorePrice.six_one_price",
                "Separate split prices suffice",
                "Pay for the coupling",
            ),
            (
                "when can two local rows clash on a six edge cut",
                "RailBridge.ShorePrice.six_split_iff",
                "Separate split prices suffice",
                "Pay for the coupling",
            ),
            (
                "ban all splits at the root of a six edge cut",
                "RailBridge.ShorePrice.accepts_split",
                "Separate split prices suffice",
                "Pay for the coupling",
            ),
            (
                "can one more repair edge on a clean six edge cut preserve the two marginal laws",
                "RailBridge.ShorePrice.six_extract",
                "Rectangle capacities suffice for arbitrary repair resources",
                "Pay for visibility",
            ),
            (
                "which capacity tests on a cut pay for a split conflict with one more repair edge",
                "RailBridge.ShorePrice.six_capacity",
                "Rectangle capacities suffice for arbitrary repair resources",
                "Pay for visibility",
            ),
            (
                "how do subspaces test repair capacities for compatible joint laws on a cut",
                "RailBridge.Interface.route_iff_subspaces",
                "Rectangle capacities suffice for arbitrary repair resources",
                "Pay for visibility",
            ),
            (
                "what Hall conditions on blocked rectangles suffice for a joint repair law",
                "RailBridge.Interface.route_iff_rectangles",
                "Rectangle capacities suffice for arbitrary repair resources",
                "Pay for visibility",
            ),
            (
                "do six visible rows admit distinct repair edges on the shore",
                "RailBridge.ShorePrice.Triples.six_rows",
                "The minority pair law pays for full internal connectivity",
                "Pay for visibility and the last connection",
            ),
            (
                "one sixth repair probability after visibility at six ports for arbitrary row probabilities",
                "RailBridge.ShorePrice.Triples.law",
                "The minority pair law pays for full internal connectivity",
                "Pay for visibility and the last connection",
            ),
            (
                "can six minority pairs meet all marked comparisons at the ports",
                "RailBridge.Trail.Ports.pair_law",
                "The minority pair law pays for full internal connectivity",
                "Pay for visibility and the last connection",
            ),
            (
                "how to partition six distinct ports into two triples on a quartic atom",
                "RailBridge.ShorePrice.atom_triples",
                "The minority pair law pays for full internal connectivity",
                "Pay for visibility and the last connection",
            ),
            (
                "one chain of repair heights for the general four thirds conjecture",
                "SymmetricLimits.four_thirds_iff_repair_heights",
                "Heights chosen separately",
                "same heights must pay",
            ),
            (
                "half integral four thirds with a filtration of class obstructions",
                "SymmetricLimits.half_integral_iff_repair_heights",
                "Heights chosen separately",
                "same heights must pay",
            ),
            (
                "does one initial law for each chain give repair heights for all upper families",
                "RailBridge.SharedJoins.accounts_iff_chains",
                "Heights chosen separately",
                "same heights must pay",
            ),
            (
                "which filtration controls the mean minimum cover price",
                "RailBridge.Height.chain_for_price",
                "Heights chosen separately",
                "same heights must pay",
            ),
            (
                "do isolated height levels give the fractional cover inequalities",
                "RailBridge.Height.separate_iff",
                "Heights chosen separately",
                "same heights must pay",
            ),
            (
                "compare Hamming lengths with all binary group seminorms for four thirds",
                "SymmetricLimits.four_thirds_iff_hamming",
                "The Hamming length can stay below",
                "Retain three quarters",
            ),
            (
                "half integral four thirds from mean step prices on a binary matrix",
                "SymmetricLimits.half_integral_iff_mean_length",
                "The Hamming length can stay below",
                "Retain three quarters",
            ),
            (
                "the exact tour optimum as a binary group length",
                "RailBridge.Transport.exact_length",
                "The Hamming length can stay below",
                "Retain three quarters",
            ),
            (
                "the subtour LP optimum as a sum of linear bit tests on the same target",
                "RailBridge.Transport.exact_hamming",
                "The Hamming length can stay below",
                "Retain three quarters",
            ),
            (
                "bound affine maps by a tour with the uniform mean input",
                "RailBridge.Transport.mean_tour",
                "The Hamming length can stay below",
                "Retain three quarters",
            ),
            (
                "can a weighted Hamming length stay below matrix rank everywhere",
                "RailBridge.Transport.no_global_domination",
                "The Hamming length can stay below",
                "Retain three quarters",
            ),
            (
                "do the step constraints retain the full target for matrix rank",
                "RailBridge.Transport.rank_comparison",
                "The Hamming length can stay below",
                "Retain three quarters",
            ),
            (
                "how many demand bits preserve the tour and subtour optima on one projection",
                "RailBridge.Transport.projected_optima",
                "A fixed projection on few bits",
                "cost of a representation",
            ),
            (
                "one projection with logarithmic dimension for all costs on a fixed subtour point",
                "RailBridge.Transport.projected_tour",
                "A fixed projection on few bits",
                "cost of a representation",
            ),
            (
                "exact LP loss from the lightest silent cut of the balanced labels",
                "RailBridge.Transport.hamming_loss_iff",
                "A fixed projection on few bits",
                "cost of a representation",
            ),
            (
                "lower bound on the number of demand bits from equal sums on two subsets",
                "RailBridge.Transport.projection_lower",
                "A fixed projection on few bits",
                "cost of a representation",
            ),
            (
                "positive value for all cut metrics needs how many bits",
                "RailBridge.Transport.exact_dimension",
                "A fixed projection on few bits",
                "cost of a representation",
            ),
            (
                "one binary label assignment for all light cuts",
                "RailBridge.Transport.light_cut_labels",
                "A fixed projection on few bits",
                "cost of a representation",
            ),
            (
                "count cuts of bounded weight at a subtour point with one tree",
                "RailBridge.Transport.light_cut_count",
                "A fixed projection on few bits",
                "cost of a representation",
            ),
            (
                "how many data bits per city retain the exact subtour LP optimum after the metric is known",
                "RailBridge.Transport.two_bit_hamming",
                "One data bit suffices",
                "full tour length",
            ),
            (
                "three rows on the LP side of the binary length comparison",
                "RailBridge.Transport.comparison_two_bits",
                "One data bit suffices",
                "full tour length",
            ),
            (
                "one data bit fails at odd order for the unit metric",
                "RailBridge.Transport.one_bit_loss",
                "One data bit suffices",
                "full tour length",
            ),
            (
                "nonzero sums on every proper member of a laminar family with two bits",
                "RailBridge.Transport.laminar_labels",
                "One data bit suffices",
                "full tour length",
            ),
            (
                "laminar cut packing with bounds on all city pairs",
                "RailBridge.Transport.laminar_packing",
                "One data bit suffices",
                "full tour length",
            ),
            (
                "can a constant number of bits retain the exact tour price after the metric is known",
                "RailBridge.Lanes.adaptive_gap",
                "A constant number of data bits retains the exact tour price",
                "Control the relative error",
            ),
            (
                "one list of tours for two permutation covers with disjoint classes that connect the cycles",
                "RailBridge.Lanes.linked_tours",
                "A constant number of data bits retains the exact tour price",
                "Control the relative error",
            ),
            (
                "why does a permutation with balanced cycles bound all affine lengths",
                "RailBridge.Transport.BalancedOn.bound",
                "A constant number of data bits retains the exact tour price",
                "Control the relative error",
            ),
            (
                "why does odd order exclude a full cycle of unit steps after subdivision",
                "RailBridge.Lanes.no_cycle",
                "A constant number of data bits retains the exact tour price",
                "Control the relative error",
            ),
            (
                "two residues per city for a fixed error in the cost of a tour at all orders",
                "RailBridge.Residues.height_interval",
                "A lower bound on cycle length pays for the connection on the same cities",
                "The same increments must pass",
            ),
            (
                "two circles with small perimeter at each level of a chain of partitions",
                "RailBridge.Residues.nested_labels",
                "A lower bound on cycle length pays for the connection on the same cities",
                "The same increments must pass",
            ),
            (
                "a forest to reconnect cycles with zero component sums at all price thresholds",
                "RailBridge.Residues.connection",
                "A lower bound on cycle length pays for the connection on the same cities",
                "The same increments must pass",
            ),
            (
                "real heights and fractional assignment for prescribed group increments",
                "RailBridge.Residues.heights_iff_assignment",
                "A lower bound on cycle length pays for the connection on the same cities",
                "The same increments must pass",
            ),
            (
                "when do perimeters and heights recover the exact tour budget",
                "RailBridge.Residues.tour_iff_heights",
                "A lower bound on cycle length pays for the connection on the same cities",
                "The same increments must pass",
            ),
            (
                "positive partition function on quartic graphs for the half integral conjecture",
                "SymmetricLimits.half_integral_iff_networks",
                "All local vertex equations can be exact at arbitrary orders",
                "The lower bound must hold for the joint sum",
            ),
            (
                "tensor contraction of local weights for general four thirds",
                "SymmetricLimits.four_thirds_iff_networks",
                "All local vertex equations can be exact at arbitrary orders",
                "The lower bound must hold for the joint sum",
            ),
            (
                "why can one incorrect vertex equation cost at most one projected tour",
                "RailBridge.Residues.projection_error",
                "All local vertex equations can be exact at arbitrary orders",
                "The lower bound must hold for the joint sum",
            ),
            (
                "what size must a closed set of correct vertices have in a modular current",
                "RailBridge.Residues.multiple_on",
                "All local vertex equations can be exact at arbitrary orders",
                "The lower bound must hold for the joint sum",
            ),
            (
                "how much can the largest term lose in a sum of positive local products",
                "RailBridge.Residues.of_network",
                "All local vertex equations can be exact at arbitrary orders",
                "The lower bound must hold for the joint sum",
            ),
            (
                "asymptotic four thirds for quartic expander families with small ratio error",
                "SymmetricLimits.half_integral_iff_expanders",
                "A common root shift preserves uniform expansion",
                "tour ratio on expander families remains open",
            ),
            (
                "general conjecture from expander families at all large even degrees",
                "SymmetricLimits.four_thirds_iff_expanders",
                "A common root shift preserves uniform expansion",
                "tour ratio on expander families remains open",
            ),
            (
                "how can two cyclic orders give uniform edge expansion",
                "RailBridge.Layers.expanding_cycles",
                "A common root shift preserves uniform expansion",
                "tour ratio on expander families remains open",
            ),
            (
                "how do separate cyclic shifts preserve the minimum cut",
                "RailBridge.Layers.rewire_cut",
                "A common root shift preserves uniform expansion",
                "tour ratio on expander families remains open",
            ),
            (
                "asymptotic tour ratio on expanders implies the positive partition function",
                "RailBridge.Layers.networks_of_expanders",
                "A common root shift preserves uniform expansion",
                "tour ratio on expander families remains open",
            ),
            (
                "half integral four thirds as an unweighted vector equation on quartic expanders",
                "SymmetricLimits.half_integral_iff_packings",
                "A vector of currents can omit all exceptions",
                "common assignment is open",
            ),
            (
                "general four thirds without prices using one vector of currents on each edge",
                "SymmetricLimits.four_thirds_iff_packings",
                "A vector of currents can omit all exceptions",
                "common assignment is open",
            ),
            (
                "bound the number of current coordinates by the squared positive excess",
                "RailBridge.Residues.pack_of_tours",
                "A vector of currents can omit all exceptions",
                "common assignment is open",
            ),
            (
                "how does one coordinate of an unweighted vector give the network lower bound",
                "RailBridge.Residues.CurrentPacking.network",
                "A vector of currents can omit all exceptions",
                "common assignment is open",
            ),
            (
                "twelve fixed tours for bipartite quartic graphs with many ten edge cuts and six disjoint balanced shores",
                "RailBridge.Paired.Ten.ten_cut_tours",
                "Any pair of factors works at width ten",
                "A common choice for arbitrary crossings with repeated endpoints remains open",
            ),
            (
                "split all ten edge cuts with a common endpoint into two colors",
                "RailBridge.Paired.Ten.split_cuts",
                "Any pair of factors works at width ten",
                "A common choice for arbitrary crossings with repeated endpoints remains open",
            ),
            (
                "why six marks suffice for missed ten edge cuts of one color",
                "RailBridge.Paired.Ten.marks",
                "Any pair of factors works at width ten",
                "A common choice for arbitrary crossings with repeated endpoints remains open",
            ),
            (
                "why a missed cut below twelve has eight vertices on each side",
                "RailBridge.Paired.Ten.missed_size",
                "Any pair of factors works at width ten",
                "A common choice for arbitrary crossings with repeated endpoints remains open",
            ),
            (
                "forced pairs agree at a shared vertex of two ten edge cuts",
                "RailBridge.Paired.Ten.pairs_agree",
                "Any pair of factors works at width ten",
                "A common choice for arbitrary crossings with repeated endpoints remains open",
            ),
            (
                "twelve tours for laminar cuts of size ten with no limit on depth",
                "RailBridge.Paired.Ten.nested_tours",
                "Every mixed choice extends across crossing ten-edge cuts",
                "Crossings with repeated endpoints remain open",
            ),
            (
                "extend any five prescribed incoming heads through nested ten edge cuts",
                "RailBridge.Paired.Ten.nested_heads",
                "Every mixed choice extends across crossing ten-edge cuts",
                "Crossings with repeated endpoints remain open",
            ),
            (
                "two complementary factors through all large nested ten edge cuts",
                "RailBridge.Paired.Ten.nested_factors",
                "Every mixed choice extends across crossing ten-edge cuts",
                "Crossings with repeated endpoints remain open",
            ),
            (
                "Hall count for slots at a parent of many children on a ten edge boundary",
                "RailBridge.Paired.Ten.hall_count",
                "Every mixed choice extends across crossing ten-edge cuts",
                "Crossings with repeated endpoints remain open",
            ),
            (
                "why does a single child slot conflict force two crossing large cuts",
                "RailBridge.Paired.Ten.no_single_conflict",
                "Every mixed choice extends across crossing ten-edge cuts",
                "Crossings with repeated endpoints remain open",
            ),
            (
                "twelve tours across crossing ten edge cuts with distinct endpoints",
                "RailBridge.Paired.Ten.matching_tours",
                "Every mixed choice extends across crossing ten-edge cuts",
                "Joint choices with repeated endpoints remain open",
            ),
            (
                "246 of 252 choices of five incoming directions at one ten edge cut",
                "RailBridge.Paired.Ten.matching_responses",
                "Every mixed choice extends across crossing ten-edge cuts",
                "Joint choices with repeated endpoints remain open",
            ),
            (
                "extend a protected boundary choice through crossing major cuts",
                "RailBridge.Paired.Ten.solve_matching",
                "Every mixed choice extends across crossing ten-edge cuts",
                "Joint choices with repeated endpoints remain open",
            ),
            (
                "simultaneous Hall inequality with four reserved slots at each child",
                "RailBridge.Paired.Ten.reserved_hall",
                "Every mixed choice extends across crossing ten-edge cuts",
                "Joint choices with repeated endpoints remain open",
            ),
            (
                "five choices for the internal links of two halves on a ten edge cut",
                "RailBridge.Paired.Ten.five_choices",
                "Every mixed choice extends across crossing ten-edge cuts",
                "Joint choices with repeated endpoints remain open",
            ),
            (
                "three binary lines and six factors give a strict ratio with 6n tours",
                "RailBridge.PairRank.Reserve.strict",
                "The even part count pays for all price levels",
                "Control the combined rank loss",
            ),
            (
                "twelve tours avoid repairs on four prescribed edges",
                "RailBridge.PairRank.Reserve.twelve",
                "The even part count pays for all price levels",
                "Control the combined rank loss",
            ),
            (
                "four spare edges after repeated joins at four edge cuts",
                "RailBridge.PairRank.Reserve.splice",
                "The even part count pays for all price levels",
                "Control the combined rank loss",
            ),
            (
                "sum of split prices from the reserve on six factors",
                "RailBridge.PairRank.Reserve.split_prices",
                "The even part count pays for all price levels",
                "Control the combined rank loss",
            ),
            (
                "proper four coloring and cut hypotheses on each cubic triple",
                "RailBridge.PairRank.WideTriples.reserve",
                "The even part count pays for all price levels",
                "Control the combined rank loss",
            ),
            (
                "rank saving on even parts of width six with three binary lines",
                "RailBridge.PairRank.six_gain",
                "The even part count pays for all price levels",
                "Control the combined rank loss",
            ),
            (
                "binary plane functions transmitted at a marked part",
                "RailBridge.PairRank.plane_saving",
                "The even part count pays for all price levels",
                "Control the combined rank loss",
            ),
            (
                "five fourths for twisted lifts of cubic graphs",
                "RailBridge.Rungs.five_fourths",
                "A fixed improvement holds for all doubled cubic graphs",
                "The exact five-eighths rate is still open",
            ),
            (
                "strict ratio on doubled bridgeless cubic graphs with two edge cuts",
                "RailBridge.Rungs.strict",
                "A fixed improvement holds for all doubled cubic graphs",
                "The exact five-eighths rate is still open",
            ),
            (
                "exact five eighths walk counts for rails and rungs",
                "RailBridge.Rungs.three_schedule",
                "A fixed improvement holds for all doubled cubic graphs",
                "The exact five-eighths rate is still open",
            ),
            (
                "parity join switches four endpoints with two choices per edge",
                "RailBridge.Rungs.switch_rows",
                "A fixed improvement holds for all doubled cubic graphs",
                "The exact five-eighths rate is still open",
            ),
            (
                "how can an exceptional pair split and stay connected in a twisted lift",
                "RailBridge.Rungs.connected_rows",
                "A fixed improvement holds for all doubled cubic graphs",
                "The exact five-eighths rate is still open",
            ),
            (
                "tree of four pin joins with a saving on every rung",
                "RailBridge.Rungs.Piece.tours",
                "Every four-pin join is a twisted lift",
                "Remove the tree restriction",
            ),
            (
                "join two twisted lifts by any bijection on four pins",
                "RailBridge.Rungs.Piece.splice",
                "Every four-pin join is a twisted lift",
                "Remove the tree restriction",
            ),
            (
                "exact counts after repeated rail pair joins",
                "RailBridge.Rungs.Flexible.sets",
                "Every four-pin join is a twisted lift",
                "Remove the tree restriction",
            ),
            (
                "can bipartite expanders always satisfy both cubic cut conditions with one coloring",
                "RailBridge.PairRank.expander_conflict",
                "A coloring always meets both cubic cut conditions on bipartite expanders",
                "Extend the substitution to a general six-edge shore",
            ),
            (
                "three even shores of width six obstruct every proper coloring",
                "RailBridge.PairRank.no_wide_partition",
                "A coloring always meets both cubic cut conditions on bipartite expanders",
                "Extend the substitution to a general six-edge shore",
            ),
            (
                "different paths for three complementary pairs through a substitution",
                "RailBridge.PairRank.SixRows.extend",
                "A coloring always meets both cubic cut conditions on bipartite expanders",
                "Extend the substitution to a general six-edge shore",
            ),
            (
                "strict tour bound after two insertions where every coloring fails",
                "RailBridge.PairRank.series_strict",
                "A coloring always meets both cubic cut conditions on bipartite expanders",
                "Extend the substitution to a general six-edge shore",
            ),
            (
                "insert a complete bipartite block along three edges with mixed bits",
                "RailBridge.PairRank.SixRows.insert_three",
                "A coloring always meets both cubic cut conditions on bipartite expanders",
                "Extend the substitution to a general six-edge shore",
            ),
            (
                "twelve tours after a six link join for every bijection of two triples",
                "RailBridge.PairRank.WideTriples.six_link_tours",
                "Every six-link join preserves the four spare edges of the inherited rows",
                "Pay for several joins",
            ),
            (
                "pay for three pairs of paths that disagree at a six edge join",
                "RailBridge.PairRank.WideTriples.join_budget",
                "Every six-link join preserves the four spare edges of the inherited rows",
                "Pay for several joins",
            ),
            (
                "fifth spare edge with three different exit colors at one label tuple",
                "RailBridge.PairRank.WideTriples.pin_price",
                "Every six-link join preserves the four spare edges of the inherited rows",
                "Pay for several joins",
            ),
            (
                "four spare edges across a join with cycles away from the active pins",
                "RailBridge.PairRank.SixRows.join",
                "Every six-link join preserves the four spare edges of the inherited rows",
                "Pay for several joins",
            ),
            (
                "eighteen tours at eleven ninths after repeated six link joins",
                "RailBridge.PairRank.SixRows.eighteen",
                "Hamiltonian factors reconnect the same paths after each join",
                "Permit cycles away from the links",
            ),
            (
                "price bound for three copies of each row through repeated joins",
                "RailBridge.PairRank.SixRows.three_copies",
                "Hamiltonian factors reconnect the same paths after each join",
                "Permit cycles away from the links",
            ),
            (
                "preserve the reserve on a host with disconnected factors",
                "RailBridge.PairRank.SixRows.factor_join",
                "Hamiltonian factors reconnect the same paths after each join",
                "Permit cycles away from the links",
            ),
            (
                "seven binary sums of three cuts bound the size of their union",
                "RailBridge.PairRank.cut_union",
                "Hamiltonian factors reconnect the same paths after each join",
                "Permit cycles away from the links",
            ),
            (
                "three lost connections cost nine internal edges in the new piece",
                "RailBridge.PairRank.split_price",
                "Hamiltonian factors reconnect the same paths after each join",
                "Permit cycles away from the links",
            ),
            (
                "twelve tours with savings on links and one internal edge per block",
                "RailBridge.SixBlock.network_tours",
                "Repeat one interior for a fixed even boundary prescription",
                "Remove the internal cut bounds",
            ),
            (
                "uniform margin below four thirds for bounded block orders",
                "RailBridge.SixBlock.uniform_network",
                "Repeat one interior for a fixed even boundary prescription",
                "Remove the internal cut bounds",
            ),
            (
                "three even boundary prescriptions with distinct exceptional cities",
                "RailBridge.SixBlock.SixShore.extend_three",
                "Repeat one interior for a fixed even boundary prescription",
                "Remove the internal cut bounds",
            ),
            (
                "one spare internal edge for six rows on a bipartite block",
                "RailBridge.SixBlock.internal_price",
                "Repeat one interior for a fixed even boundary prescription",
                "Remove the internal cut bounds",
            ),
            (
                "lift the quotient rank with internal allowances",
                "RailBridge.SixBlock.lift_rank",
                "Repeat one interior for a fixed even boundary prescription",
                "Remove the internal cut bounds",
            ),
            (
                "preserve quotient repair capacities on disconnected rows",
                "RailBridge.SixBlock.lift_budget",
                "Repeat one interior for a fixed even boundary prescription",
                "Remove the internal cut bounds",
            ),
            (
                "majority at six ports preserves expansion for bounded block orders",
                "RailBridge.SixBlock.expands",
                "Repeat one interior for a fixed even boundary prescription",
                "Remove the internal cut bounds",
            ),
            (
                "a bipartite block accepts any three even boundary prescriptions",
                "RailBridge.SixBlock.Separated.responds",
                "Repeat one interior for a fixed even boundary prescription",
                "Remove the internal cut bounds",
            ),
            (
                "when does a prescribed coloring on six ports extend to a two factor of degree two",
                "RailBridge.SixBlock.two_factor_iff",
                "Two connected quotient colors suffice for every internal repair",
                "Control the internal connectivity cost",
            ),
            (
                "possible exceptional cities away from the single edge in conflict",
                "RailBridge.SixBlock.exception_iff",
                "Two connected quotient colors suffice for every internal repair",
                "Control the internal connectivity cost",
            ),
            (
                "a single conflict explains failure of prescribed degrees on a six edge shore",
                "RailBridge.SixBlock.factor_or_conflict",
                "Two connected quotient colors suffice for every internal repair",
                "Control the internal connectivity cost",
            ),
            (
                "all but two cities can serve as the only exception",
                "RailBridge.SixBlock.SixShore.choices",
                "Two connected quotient colors suffice for every internal repair",
                "Control the internal connectivity cost",
            ),
            (
                "odd set charge controls the cuts of mixed cities",
                "RailBridge.SixBlock.fault_bound",
                "Two connected quotient colors suffice for every internal repair",
                "Control the internal connectivity cost",
            ),
            (
                "Tutte perfect matching by induction on disjoint tight odd sets",
                "RailBridge.SixBlock.Room.partners",
                "Two connected quotient colors suffice for every internal repair",
                "Control the internal connectivity cost",
            ),
            (
                "can two long complementary factors with harmonic mean cycle length 25 give a strict tour bound",
                "RailBridge.CycleMixture.long_tours",
                "Every pair of factors admits light vertex charges",
                "Choose the rows and their vertex weights together",
            ),
            (
                "tour ratio from a girth bound without any factor search",
                "RailBridge.CycleMixture.girth_tours",
                "Every pair of factors admits light vertex charges",
                "Choose the rows and their vertex weights together",
            ),
            (
                "mean vertex charge on marked complementary pairs mixed with uniform even subgraphs",
                "RailBridge.CycleMixture.marked_tours",
                "Every pair of factors admits light vertex charges",
                "Choose the rows and their vertex weights together",
            ),
            (
                "girth and expansion parameter for a strict tour bound on quartic expanders",
                "RailBridge.CycleMixture.expander_tours",
                "Every pair of factors admits light vertex charges",
                "Choose the rows and their vertex weights together",
            ),
            (
                "same strict ratio from long cycles after two insertions that defeat every proper coloring",
                "RailBridge.CycleMixture.series_tours",
                "Every pair of factors admits light vertex charges",
                "Choose the rows and their vertex weights together",
            ),
            (
                "does a path substitution preserve the marked certificate at zero vertex weights",
                "RailBridge.CycleMixture.Witness.passage",
                "Every pair of factors admits light vertex charges",
                "Choose the rows and their vertex weights together",
            ),
            (
                "smaller weight on both sides of a cut for a uniform even mixture",
                "RailBridge.CycleMixture.Fits.tours",
                "Every pair of factors admits light vertex charges",
                "Choose the rows and their vertex weights together",
            ),
            (
                "minimum cut to the heaviest free part for both charges",
                "RailBridge.CycleMixture.Fits.price",
                "Every pair of factors admits light vertex charges",
                "Choose the rows and their vertex weights together",
            ),
            (
                "can all balanced six edge cuts have distinct left colors on bipartite expanders",
                "RailBridge.OddRing.family",
                "One coloring gives distinct left colors on all balanced six-edge cuts",
                "Handle simultaneous balanced cuts",
            ),
            (
                "why do eight gaps force a repeated color by matching parity",
                "RailBridge.OddRing.four_on_six",
                "One coloring gives distinct left colors on all balanced six-edge cuts",
                "Handle simultaneous balanced cuts",
            ),
            (
                "insert odd blocks to violate the first cubic condition on a balanced cut",
                "RailBridge.OddRing.obstruction",
                "One coloring gives distinct left colors on all balanced six-edge cuts",
                "Handle simultaneous balanced cuts",
            ),
            (
                "strict tour bound through a chain of eight odd blocks",
                "RailBridge.OddRing.strict",
                "One coloring gives distinct left colors on all balanced six-edge cuts",
                "Handle simultaneous balanced cuts",
            ),
            (
                "preserve the long factor bound through eight odd blocks with repeated colors",
                "RailBridge.OddRing.long_factors",
                "One coloring gives distinct left colors on all balanced six-edge cuts",
                "Handle simultaneous balanced cuts",
            ),
            (
                "one distinct internal repair edge for each complementary pair with no link repairs",
                "RailBridge.SixBlock.Choices.bound",
                "Repeat one interior for a fixed even boundary prescription",
                "Extend the local repair guarantee",
            ),
            (
                "five fourths for a network of complete bipartite blocks on six cities",
                "RailBridge.SixBlock.sixteen_tours",
                "Repeat one interior for a fixed even boundary prescription",
                "Extend the local repair guarantee",
            ),
            (
                "seven sixths with eight cities per block and six ports",
                "RailBridge.SixBlock.twenty_four_tours",
                "Repeat one interior for a fixed even boundary prescription",
                "Extend the local repair guarantee",
            ),
            (
                "eleven ninths on a network of nine city blocks for all link orders",
                "RailBridge.OddRing.eighteen_tours",
                "Repeat one interior for a fixed even boundary prescription",
                "Extend the local repair guarantee",
            ),
            (
                "exact repair counts on six port blocks with distinct repairs",
                "RailBridge.SixBlock.Choices.rows",
                "Repeat one interior for a fixed even boundary prescription",
                "Extend the local repair guarantee",
            ),
            (
                "five fourths on a network of different blocks with six ports",
                "RailBridge.SixBlock.varied_tours",
                "Repeat one interior for a fixed even boundary prescription",
                "Extend the local repair guarantee",
            ),
            (
                "repeated insertion on mixed triples with disjoint repairs and fixed number of pairs",
                "RailBridge.SixBlock.Repaired.insert",
                "Repeat one interior for a fixed even boundary prescription",
                "Extend the local repair guarantee",
            ),
            (
                "different requests on six ports avoid prescribed repair edges by Hall",
                "RailBridge.SixBlock.Choices.assign",
                "Repeat one interior for a fixed even boundary prescription",
                "Extend the local repair guarantee",
            ),
            (
                "different blocks preserve the link repair counts on the quotient",
                "RailBridge.SixBlock.Repaired.expand",
                "Repeat one interior for a fixed even boundary prescription",
                "Extend the local repair guarantee",
            ),
            (
                "twelve tours after two outgoing links pass through one new city per block",
                "RailBridge.SixBlock.junction_tours",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "seven city block with a repeated port and savings on unchanged links",
                "RailBridge.SixBlock.junction_tours",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "separate every pair of outgoing links at least twice in six assignments",
                "RailBridge.SixBlock.separate_exits",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "disjoint connected choices of outgoing arcs from exits away from a root",
                "RailBridge.SixBlock.choices_of_exits",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "repair each row that misses the new city with a different available half edge",
                "RailBridge.SixBlock.Repaired.pinch",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "arbitrary disjoint pairs of distant links share new cities without a common orientation",
                "RailBridge.SixBlock.pair_tours",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "budget on each half of a link after two links pass through one city",
                "RailBridge.SixBlock.pinch_repairs",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "all six ports agree in at most one binary cycle in sixteen",
                "RailBridge.SixBlock.constant_rate",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "a row misses two distant links with probability one quarter",
                "RailBridge.SixBlock.two_misses",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "eight connected sets use each internal edge at most five times for a constant port request",
                "RailBridge.SixBlock.Choices.supplements",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "a new label at the shared city needs four paid halves",
                "RailBridge.SixBlock.pinch_labels",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "four thirds when the cities outside the blocks form an independent set",
                "RailBridge.SixBlock.independent_tours",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "choose pairings at all independent degree four cities to keep six edges between terminals",
                "RailBridge.SixBlock.split_links",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "one of two allowed pairings of the four incident ends preserves the cut bound",
                "RailBridge.SixBlock.turn_choice",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "two tight cuts force different pairings and lose two exits under intersection and union",
                "RailBridge.SixBlock.strict_width",
                "Two connected quotient colors suffice for every internal repair",
                "Can twelve tours suffice for arbitrary pairs",
            ),
            (
                "one endpoint of each edge in a copy of a six eight or nine city template",
                "RailBridge.SixBlock.Cover.small_tours",
                "Two connected quotient colors suffice for every internal repair",
                "Can the edges outside all certified blocks form a matching",
            ),
            (
                "local witness at each edge from a minimal shore without a supplied partition",
                "RailBridge.SixBlock.Cover.local_tours",
                "Two connected quotient colors suffice for every internal repair",
                "Can the edges outside all certified blocks form a matching",
            ),
            (
                "when do two minimal six edge shores overlap or coincide",
                "RailBridge.SixBlock.Cover.Minimal.unique",
                "Two connected quotient colors suffice for every internal repair",
                "Can the edges outside all certified blocks form a matching",
            ),
            (
                "when do internal edge counts force an induced copy with the correct ports",
                "RailBridge.SixBlock.Cover.Copy.certify",
                "Two connected quotient colors suffice for every internal repair",
                "Can the edges outside all certified blocks form a matching",
            ),
            (
                "twelve tours for adjacent new cities where two paths meet and omit different classes",
                "RailBridge.SixBlock.routed_tours",
                "Equal omissions suffice for adjacent cities in fixed rows",
                "Can arbitrary disjoint triples",
            ),
            (
                "prescribe classes for two disjoint triples of links through adjacent cities",
                "RailBridge.SixBlock.prescribed_tours",
                "Equal omissions suffice for adjacent cities in fixed rows",
                "Can arbitrary disjoint triples",
            ),
            (
                "why a segment at consecutive new cities pays for only one repair",
                "RailBridge.SixBlock.Turns.once",
                "Equal omissions suffice for adjacent cities in fixed rows",
                "Can arbitrary disjoint triples",
            ),
            (
                "one constant color tests all prescriptions on a marked edge set",
                "RailBridge.Precolor.universal",
                "Four unmarked exits at minimum cut six",
                "Which groups of marks",
            ),
            (
                "unmarked exits distinct prescribed colors and vertex charges for connected classes",
                "RailBridge.Precolor.extend",
                "Four unmarked exits at minimum cut six",
                "Which groups of marks",
            ),
            (
                "repeat budget after the first mark of each prescribed color",
                "RailBridge.Precolor.repeats",
                "One more repeated mark for connected classes",
                "Which groups of marks",
            ),
            (
                "two marks of each color extend to connected spanning classes",
                "RailBridge.Precolor.twice",
                "One more repeated mark for connected classes",
                "Which groups of marks",
            ),
            (
                "five unmarked exits per cut suffice to extend three prescribed colors",
                "RailBridge.Precolor.residual",
                "Four unmarked exits at minimum cut six",
                "Which groups of marks",
            ),
            (
                "twelve tours with meetings on three arbitrary disjoint triples or six pairs of links",
                "RailBridge.SixBlock.group_tours",
                "Arbitrary disjoint triples admit three connected classes",
                "Do four disjoint triples",
            ),
            (
                "multiple symmetric exchange to separate disjoint pairs of edges in connected spanning classes",
                "RailBridge.Precolor.separate_pairs",
                "Arbitrary disjoint triples admit three connected classes",
                "Do four disjoint triples",
            ),
            (
                "two bounds on group sizes for distinct colors within each group of edges",
                "RailBridge.Precolor.groups",
                "Arbitrary disjoint triples admit three connected classes",
                "Do four disjoint triples",
            ),
            (
                "assign different classes to links when a pair costs one and a triple costs two",
                "RailBridge.SixBlock.group_classes",
                "Arbitrary disjoint triples admit three connected classes",
                "Do four disjoint triples",
            ),
            (
                "twelve tours with two marked triples at every vertex and doubled spokes",
                "RailBridge.SixBlock.Spokes.tours",
                "Arbitrary disjoint triples admit three connected classes",
                "Can the links meet across shores?",
            ),
            (
                "preserve earlier marks at degree six through repeated replacement and port responses",
                "RailBridge.SixBlock.Orders.replace",
                "Arbitrary disjoint triples admit three connected classes",
                "Can the links meet across shores?",
            ),
            (
                "each order has two connected even rows without three connected spanning classes",
                "RailBridge.SixBlock.order_tours",
                "Arbitrary disjoint triples admit three connected classes",
                "Can the links meet across shores?",
            ),
            (
                "triangle with doubled spokes responds to all even port requests",
                "RailBridge.SixBlock.Spokes.response",
                "Arbitrary disjoint triples admit three connected classes",
                "Can the links meet across shores?",
            ),
            (
                "match two disjoint triples on three spanning trees before the choice of an omitted label",
                "RailBridge.Precolor.two_triples",
                "One partition separates two triples on three spanning trees",
                "Can more groups use the same omissions",
            ),
            (
                "equitable counts of marked edges in connected spanning classes to within one",
                "RailBridge.Precolor.equitable",
                "One partition separates two triples on three spanning trees",
                "Can more groups use the same omissions",
            ),
            (
                "transfer one mark by the tight sets of the supermodular deficit test",
                "RailBridge.Precolor.transfer_mark",
                "One partition separates two triples on three spanning trees",
                "Can more groups use the same omissions",
            ),
            (
                "add two disjoint triples at successive nested six edge cuts and retain all earlier groups",
                "RailBridge.SixBlock.GroupOrders.expand",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "two arbitrary triples inside a six edge shore with fixed labels for all even port requests",
                "RailBridge.SixBlock.shore_triples",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "regroup exposed links into arbitrary triples across pieces at different layers",
                "RailBridge.SixBlock.Flexible.regroup",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "expose three links per piece and retain one internal triple through successive replacements",
                "RailBridge.SixBlock.Flexible.expand",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "prescribe distinct labels on the second triple for all even port requests",
                "RailBridge.SixBlock.shore_expose",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "use a bipartite edge coloring to give distinct labels within two overlapping families of groups",
                "RailBridge.Precolor.two_families",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "one more mark than colors on each of many graphs with disjoint spanning trees",
                "RailBridge.Precolor.many_pieces",
                "Two connected colors suffice for four marks in each graph",
                "Can k+2 marks per graph",
            ),
            (
                "refine equalities of marks by exchange into an empty color",
                "RailBridge.Precolor.refine_marks",
                "Two connected colors suffice for four marks in each graph",
                "Can k+2 marks per graph",
            ),
            (
                "split the marks into two parts so each pair across can have the repeated color",
                "RailBridge.Precolor.repeat_split",
                "Two connected colors suffice for four marks in each graph",
                "Can k+2 marks per graph",
            ),
            (
                "force all colors on two parts by a common group for their empty slots",
                "RailBridge.Precolor.fill_slots",
                "Two connected colors suffice for four marks in each graph",
                "Can k+2 marks per graph",
            ),
            (
                "expose six links per graph for groups across pieces with three colors",
                "RailBridge.SixBlock.port_six",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "combine pieces with six exposed links and others with three",
                "RailBridge.SixBlock.Flexible.combine",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "five marks per graph on three edge disjoint spanning trees",
                "RailBridge.FiveMarks.five",
                "One partition separates two triples on three spanning trees",
                "Can the sharp five-mark proof",
            ),
            (
                "sixteen binary coefficients for the differences on five marks",
                "RailBridge.FiveMarks.projection",
                "One partition separates two triples on three spanning trees",
                "Can the sharp five-mark proof",
            ),
            (
                "replace unmarked directions by basis vectors without loss of full rank",
                "RailBridge.FiveMarks.FullRank.extend",
                "One partition separates two triples on three spanning trees",
                "Can the sharp five-mark proof",
            ),
            (
                "choose local parts before the labels for two pairs and a singleton",
                "RailBridge.FiveMarks.select_parts",
                "One partition separates two triples on three spanning trees",
                "Can the sharp five-mark proof",
            ),
            (
                "six marks fail for a triangle with doubled spokes and three colors",
                "RailBridge.FiveMarks.six_fail",
                "One partition separates two triples on three spanning trees",
                "Can the sharp five-mark proof",
            ),
            (
                "three parts with a common group of auxiliary positions",
                "RailBridge.Precolor.SlotRule.parts",
                "One partition separates two triples on three spanning trees",
                "Can the sharp five-mark proof",
            ),
            (
                "six marks per graph with one exception for each omitted label",
                "RailBridge.SixMarks.six",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "distinct labels in groups across graphs after each omission",
                "RailBridge.SixMarks.across_pieces",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "one arrangement for all pairings and omissions on twenty four binary coefficients",
                "RailBridge.SixMarks.arrange",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "one code for all six possible free marks",
                "RailBridge.SixMarks.one_code",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "odd sums of binary minors for the five equations",
                "RailBridge.SixMarks.test_sound",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "nine marks with one exception at minimum cut six",
                "RailBridge.SixMarks.nine",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "expose nine links in the initial network for later groups",
                "RailBridge.SixBlock.root_nine",
                "One partition separates two triples on three spanning trees",
                "Can the three orders separate arbitrary triples",
            ),
            (
                "do factor exits give a strict tour bound with cycles of length twelve",
                "RailBridge.CycleMixture.exit_tours",
                "The exit count estimate suffices at minimum length ten",
                "Choose the rows and their vertex weights together",
            ),
            (
                "tour ratio from girth twelve with arbitrary ten edge cuts",
                "RailBridge.CycleMixture.girth_exit_tours",
                "The exit count estimate suffices at minimum length ten",
                "Choose the rows and their vertex weights together",
            ),
            (
                "girth twelve and expansion parameter three for quartic expanders",
                "RailBridge.CycleMixture.expander_exit_tours",
                "The exit count estimate suffices at minimum length ten",
                "Choose the rows and their vertex weights together",
            ),
            (
                "does the certificate with an exit discount remain valid after path substitutions",
                "RailBridge.CycleMixture.exit_witness",
                "The exit count estimate suffices at minimum length ten",
                "Choose the rows and their vertex weights together",
            ),
            (
                "sharp root allowance for permitted repair edges on four blocks with a clean boundary",
                "RailBridge.Paired.permitted_allowance",
                "A clean six-edge cut keeps the sharp unrestricted root allowance",
                "Construct visible laws for each signed price test",
            ),
            (
                "three fixed tours when a cut of sixteen edges separates arbitrarily large shores",
                "RailBridge.SparseCuts.three_tours",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Allow cuts of size six between large shores",
            ),
            (
                "exact turns on opposite factors without an expansion bound",
                "RailBridge.SparseCuts.three_walks",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Allow cuts of size six between large shores",
            ),
            (
                "choose connectors when conflicts can involve many edges at once",
                "RailBridge.SparseCuts.select",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Allow cuts of size six between large shores",
            ),
            (
                "one partition to bound blocked edges after deletions",
                "RailBridge.SparseCuts.regions",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Allow cuts of size six between large shores",
            ),
            (
                "protect core cuts for every subset of the connectors",
                "RailBridge.SparseCuts.choose",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Allow cuts of size six between large shores",
            ),
            (
                "four walk costs on each side of two links",
                "TourAmplification.link_bound_iff",
                "Independent choices of closed parity suffice in two cost tables",
                "Prove the joint inequality on the same weighted graph",
            ),
            (
                "reverse a copy and send one open walk to each port",
                "TourAmplification.Joint.mirror",
                "Independent choices of closed parity suffice in two cost tables",
                "Prove the joint inequality on the same weighted graph",
            ),
            (
                "both orders of two links across a cut of mass one",
                "TourAmplification.both_orders",
                "Independent choices of closed parity suffice in two cost tables",
                "Prove the joint inequality on the same weighted graph",
            ),
            (
                "delete an endpoint with two half edges from a fractional path",
                "TourAmplification.endpoint",
                "Independent choices of closed parity suffice in two cost tables",
                "Prove the joint inequality on the same weighted graph",
            ),
            (
                "common convex combination of open and closed walk costs",
                "TourAmplification.common_mix",
                "Independent choices of closed parity suffice in two cost tables",
                "Prove the joint inequality on the same weighted graph",
            ),
            (
                "can removable cycles cover all edges with joint weight at most one third on distant pairs",
                "RailBridge.RemovableCycles.exists_cover",
                "The removable cycle cover can keep all pair weights after normalization",
                "delete vertex-disjoint cycles",
            ),
            (
                "are all six pair weights equal in a four edge cut of a removable cycle cover",
                "RailBridge.RemovableCycles.Cover.tight",
                "The removable cycle cover can keep all pair weights after normalization",
                "delete vertex-disjoint cycles",
            ),
            (
                "cheap detour around any edge with a connected even remainder",
                "RailBridge.RemovableCycles.detour",
                "The removable cycle cover can keep all pair weights after normalization",
                "delete vertex-disjoint cycles",
            ),
            (
                "when do odd visits to city copies force connectivity after projection",
                "TourAmplification.Visits.forces_iff",
                "Independent lists of three neighbors can always cost at most three fractional paths",
                "Choose the visits and the full vector together",
            ),
            (
                "exact mean cost of connected walks on a split graph",
                "TourAmplification.Visits.minimum",
                "Independent lists of three neighbors can always cost at most three fractional paths",
                "Choose the visits and the full vector together",
            ),
            (
                "four cut quotas for one closed and two open walks",
                "TourAmplification.Visits.joint",
                "Independent lists of three neighbors can always cost at most three fractional paths",
                "Choose the visits and the full vector together",
            ),
            (
                "three possible neighbors at each center bound the joint walk cost",
                "TourAmplification.Visits.three",
                "Independent lists of three neighbors can always cost at most three fractional paths",
                "Choose the visits and the full vector together",
            ),
            (
                "one closed walk and one open walk total cost three times the fractional path",
                "TourAmplification.Data.pair",
                "The mean parity demand suffices for arbitrary random odd sets",
                "Save the excess of the open cost over the fractional cost",
            ),
            (
                "minimum mean cost to change parity for a prescribed law of destinations",
                "TourAmplification.destination_minimum",
                "The mean parity demand suffices for arbitrary random odd sets",
                "Save the excess of the open cost over the fractional cost",
            ),
            (
                "common spanning tree for all destination probabilities",
                "TourAmplification.destination_walks",
                "The mean parity demand suffices for arbitrary random odd sets",
                "Save the excess of the open cost over the fractional cost",
            ),
            (
                "strict increase of the tour ratio above one at every finite order",
                "TourAmplification.increase",
                "Independent constants suffice for one closed walk and two open walks",
                "Prove the joint inequality on the same weighted graph",
            ),
            (
                "one closed walk and two open walks on the same fractional path",
                "TourAmplification.real_iff_joint",
                "Independent constants suffice for one closed walk and two open walks",
                "Prove the joint inequality on the same weighted graph",
            ),
            (
                "half integral joint path cost three branches",
                "TourAmplification.half_iff_joint",
                "Independent constants suffice for one closed walk and two open walks",
                "Prove the joint inequality on the same weighted graph",
            ),
            (
                "extreme subtour point edge mass at least two thirds",
                "TourAmplification.heavy",
                "Independent constants suffice for one closed walk and two open walks",
                "Prove the joint inequality on the same weighted graph",
            ),
            (
                "nine cubic bipartite walks use each edge eight times",
                "CubicShores.nine_walks",
                "Each matching can pay for three disjoint connections",
                "Allow crossing four-edge cuts",
            ),
            (
                "strict tour ratio on cubic bipartite graphs with noncrossing four edge cuts",
                "CubicShores.strict_tours",
                "Each matching can pay for three disjoint connections",
                "Allow crossing four-edge cuts",
            ),
            (
                "proper edge coloring protecting a family of compatible four edge cuts",
                "CubicShores.protect",
                "Each matching can pay for three disjoint connections",
                "Allow crossing four-edge cuts",
            ),
            (
                "independent light weights from one third on unequal squares",
                "CubicShores.unequal_squares",
                "Each matching can pay for three disjoint connections",
                "Allow crossing four-edge cuts",
            ),
            (
                "square price bound from mean edge counts and single edge frequencies",
                "CubicShores.weighted_tour",
                "Each matching can pay for three disjoint connections",
                "Allow crossing four-edge cuts",
            ),
            (
                "three prescribed spare squares start at one quarter",
                "CubicShores.with_spares",
                "Each matching can pay for three disjoint connections",
                "Allow crossing four-edge cuts",
            ),
            (
                "six exits between cycles after omission of a color on a cubic bipartite graph",
                "CubicShores.six_exits",
                "Each matching can pay for three disjoint connections",
                "Allow crossing four-edge cuts",
            ),
            (
                "tour hull membership of the half point on two square factors of a simple atom",
                "RailBridge.SquareSwitch.Switches.atom_hull",
                "Any pair of factors works at width ten",
                "Allow mixed width eight when a fixed factor misses a six-edge cut",
            ),
            (
                "exact probabilities of square switches that form a single cycle",
                "RailBridge.SquareSwitch.Switches.switch_hull",
                "Any pair of factors works at width ten",
                "Allow mixed width eight when a fixed factor misses a six-edge cut",
            ),
            (
                "prescribe two square choices and keep all others fair",
                "RailBridge.SquareSwitch.Switches.prescribe",
                "Any pair of factors works at width ten",
                "Allow mixed width eight when a fixed factor misses a six-edge cut",
            ),
            (
                "hamiltonian cycles with exact mean for all signed symmetric costs on square factors",
                "RailBridge.SquareSwitch.Switches.hamilton_tours",
                "Any pair of factors works at width ten",
                "Allow mixed width eight when a fixed factor misses a six-edge cut",
            ),
            (
                "different cut weights for fixed and mixed factors with four spare edges",
                "RailBridge.SquareSwitch.Switches.joint",
                "Any pair of factors works at width ten",
                "Allow mixed width eight when a fixed factor misses a six-edge cut",
            ),
            (
                "two even factors with arbitrarily long cycles and extra weight on squares",
                "RailBridge.SquareSwitch.Switches.common_weights",
                "Any pair of factors works at width ten",
                "Allow mixed width eight when a fixed factor misses a six-edge cut",
            ),
            (
                "a six edge cut missed by a fixed factor with mixed width twelve",
                "RailBridge.SquareSwitch.Switches.six_twelve",
                "Any pair of factors works at width ten",
                "Allow mixed width eight when a fixed factor misses a six-edge cut",
            ),
            (
                "mean component count for switches with unequal edge weights",
                "RailBridge.SquareSwitch.Switches.Rates.average",
                "Any pair of factors works at width ten",
                "Allow mixed width eight when a fixed factor misses a six-edge cut",
            ),
            (
                "fixed tours for arbitrary visits on two factors of squares",
                "RailBridge.SquareSwitch.Switches.tours",
                "Any pair of factors works at width ten",
                "Allow mixed width eight when a fixed factor misses a six-edge cut",
            ),
            (
                "exact quotas on all turns with four spare edges on square factors",
                "RailBridge.SquareSwitch.Switches.spare",
                "Any pair of factors works at width ten",
                "Allow mixed width eight when a fixed factor misses a six-edge cut",
            ),
            (
                "why a mixed square row cannot miss a six edge cut on an atom",
                "RailBridge.SquareSwitch.Switches.of_atom",
                "Any pair of factors works at width ten",
                "Allow mixed width eight when a fixed factor misses a six-edge cut",
            ),
            (
                "one sixteenth for repairs from independent switches on squares",
                "RailBridge.SquareSwitch.Switches.average",
                "Any pair of factors works at width ten",
                "Allow mixed width eight when a fixed factor misses a six-edge cut",
            ),
            (
                "a uniform saving on each cap edge with two square factors",
                "RailBridge.SquareSwitch.Switches.uniform",
                "Any pair of factors works at width ten",
                "Allow mixed width eight when a fixed factor misses a six-edge cut",
            ),
            (
                "three fixed tours for arbitrarily many factor cycles and long paths",
                "RailBridge.StableTrees.three_tours",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Permit narrow cuts of the first factor",
            ),
            (
                "three walks with exact turns on quartic expanders of large girth",
                "RailBridge.StableTrees.large_girth",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Permit narrow cuts of the first factor",
            ),
            (
                "a conflict free connection from the repair rank and the sum of two degrees",
                "RailBridge.StableTrees.connection",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Permit narrow cuts of the first factor",
            ),
            (
                "three sets of changes on any Euler circuit at large girth",
                "RailBridge.StableTrees.common_changes",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Permit narrow cuts of the first factor",
            ),
            (
                "three tours after path expansion with a common girth threshold",
                "RailBridge.StableTrees.girth_tours",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Permit narrow cuts of the first factor",
            ),
            (
                "nine tours for weights in thirds on a binary tree of tight cuts",
                "RailBridge.ThirdCuts.nine_tours",
                "A separate two-thirds law works on each auxiliary graph",
                "Handle arbitrary denominators on the same trees",
            ),
            (
                "nine walks with four uses of each copy on a tree of cuts of size six",
                "RailBridge.ThirdCuts.nine_walks",
                "A separate two-thirds law works on each auxiliary graph",
                "Handle arbitrary denominators on the same trees",
            ),
            (
                "third integral points with strict cycle cuts give nine fixed tours",
                "RailBridge.ThirdCuts.cycle_nine_tours",
                "A separate two-thirds law works on each auxiliary graph",
                "Handle arbitrary denominators on the same trees",
            ),
            (
                "one contact triple for both children in all twelve boundary patterns",
                "RailBridge.ThirdCuts.joint",
                "A separate two-thirds law works on each auxiliary graph",
                "Handle arbitrary denominators on the same trees",
            ),
            (
                "four thirds at arbitrary depth when three times the point is integral",
                "RailBridge.ThirdCuts.four_thirds",
                "A separate two-thirds law works on each auxiliary graph",
                "Handle arbitrary denominators on the same trees",
            ),
            (
                "three fixed tours from an alternating factor with at most three cycles",
                "RailBridge.FactorBridges.three_tours",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Allow arbitrarily many cycles in both factors",
            ),
            (
                "three walks give odd total use twice to every pair from opposite factors",
                "RailBridge.FactorBridges.three_walks",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Allow arbitrarily many cycles in both factors",
            ),
            (
                "partition an even graph with four exceptional vertices and a cut that splits them in pairs",
                "RailBridge.FactorBridges.four_tips",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Allow arbitrarily many cycles in both factors",
            ),
            (
                "divide the residual copies after two doubled connectors join the cycles",
                "RailBridge.FactorBridges.divide_left",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Allow arbitrarily many cycles in both factors",
            ),
            (
                "one Euler circuit three sets of changes from three alternating cycles",
                "RailBridge.FactorBridges.three_changes",
                "Three walks always suffice on a simple bipartite quartic graph",
                "Allow arbitrarily many cycles in both factors",
            ),
            (
                "one budget for initial visibility and the last repair across all boundary colorings",
                "RailBridge.ShorePrice.pooled_budget",
                "The marked pair frequencies leave one twelfth on each edge after visibility",
                "Construct visible laws for each signed price test",
            ),
            (
                "pass the signed price test with a triple from two local row laws",
                "RailBridge.ShorePrice.pooled_test",
                "The marked pair frequencies leave one twelfth on each edge after visibility",
                "Construct visible laws for each signed price test",
            ),
            (
                "use two shores after root deletion and count the last repair with three bits",
                "RailBridge.ShorePrice.two_shores",
                "The marked pair frequencies leave one twelfth on each edge after visibility",
                "Construct visible laws for each signed price test",
            ),
            (
                "split threshold on an atom with initial repairs on each side",
                "RailBridge.ShorePrice.atom_budget",
                "The marked pair frequencies leave one twelfth on each edge after visibility",
                "Construct visible laws for each signed price test",
            ),
            (
                "exterior stays connected after root deletion with repeated exterior ports",
                "RailBridge.ShorePrice.outside_connected",
                "The marked pair frequencies leave one twelfth on each edge after visibility",
                "Construct visible laws for each signed price test",
            ),
            (
                "one bit changes when the exterior removes a specified split from all three",
                "RailBridge.ShorePrice.exterior_bit",
                "The marked pair frequencies leave one twelfth on each edge after visibility",
                "Construct visible laws for each signed price test",
            ),
            (
                "half the sum of three residual terminal cut bounds for different splits",
                "RailBridge.ShorePrice.shared_law",
                "The marked pair frequencies leave one twelfth on each edge after visibility",
                "Construct visible laws for each signed price test",
            ),
            (
                "exact tour gap at logarithmic girth for a uniform optimal point",
                "RailBridge.GirthTours.sharp",
                "Large girth alone gives a ratio near one for uniform optimal points",
                "Pay for the joins across sparse cuts",
            ),
            (
                "test four thirds at logarithmic girth with sparse cuts",
                "RailBridge.GirthTours.logarithmic_test",
                "Large girth alone gives a ratio near one for uniform optimal points",
                "Pay for the joins across sparse cuts",
            ),
            (
                "expander tests at degrees one more than a prime",
                "SymmetricLimits.prime_degrees",
                "Large girth alone gives a ratio near one for uniform optimal points",
                "Pay for the joins across sparse cuts",
            ),
            (
                "a strict metric on lifted cities with the same LP optima and a specified tour ratio",
                "RailBridge.GirthTours.positive_lift",
                "Large girth alone gives a ratio near one for uniform optimal points",
                "Pay for the joins across sparse cuts",
            ),
            (
                "a uniform bipartite lift with large girth and the same cost for all symmetric tables",
                "RailBridge.GirthTours.girth_lift",
                "Large girth alone gives a ratio near one for uniform optimal points",
                "Pay for the joins across sparse cuts",
            ),
            (
                "four thirds when a sparse set meets all cycles of length at most six",
                "RailBridge.GirthTours.cover_six",
                "A sparse set can meet all squares of the complete bipartite regions",
                "Pay for dense groups of short cycles",
            ),
            (
                "a ratio near one with squares at all cities and a cover of longer cycles",
                "RailBridge.GirthTours.longer_cover",
                "A sparse set can meet all squares of the complete bipartite regions",
                "Pay for dense groups of short cycles",
            ),
            (
                "the total charged endpoints of high paid degree in all factors",
                "RailBridge.GirthTours.summed_endpoints",
                "A sparse set can meet all squares of the complete bipartite regions",
                "Pay for dense groups of short cycles",
            ),
            (
                "one budget for small and large components with sparse short cycles",
                "RailBridge.GirthTours.sparse_rank",
                "A sparse set can meet all squares of the complete bipartite regions",
                "Pay for dense groups of short cycles",
            ),
            (
                "one girth threshold gives a tour ratio near one for all even degrees",
                "RailBridge.GirthTours.near_one",
                "Girth six suffices for factor width at all expansion rates",
                "Permit short cycles and arbitrary expansion constants",
            ),
            (
                "girth six linear degree threshold for expanders gives a strict four thirds bound",
                "RailBridge.GirthTours.girth_six",
                "Girth six suffices for factor width at all expansion rates",
                "Permit short cycles and arbitrary expansion constants",
            ),
            (
                "two tour lists protect specified edges at arbitrary even degree with high girth",
                "RailBridge.GirthTours.expander_tours",
                "Girth six suffices for factor width at all expansion rates",
                "Permit short cycles and arbitrary expansion constants",
            ),
            (
                "joint repair cost of all factors with equal savings at large degree",
                "RailBridge.GirthTours.uniform_rank",
                "Girth six suffices for factor width at all expansion rates",
                "Permit short cycles and arbitrary expansion constants",
            ),
            (
                "minimum internal degree and exponential growth of a shore with few exits",
                "RailBridge.GirthTours.shore_width",
                "Girth six suffices for factor width at all expansion rates",
                "Permit short cycles and arbitrary expansion constants",
            ),
            (
                "each color pair can select a Hamiltonian side with cycles of length six or more on the other side",
                "RailBridge.CubicLinks.alternating_sides",
                "Two disjoint connectors in each cycle quotient suffice without a joint test",
                "Pay for a deficit of links",
            ),
            (
                "count a link only once in the union of the boundaries for three cycle partitions",
                "RailBridge.CubicLinks.Shares.iff_pack",
                "Two disjoint connectors in each cycle quotient suffice without a joint test",
                "Pay for a deficit of links",
            ),
            (
                "length ten on the other side gives four spare edges for repeated joins",
                "RailBridge.CubicLinks.alternating_reserve",
                "Two disjoint connectors in each cycle quotient suffice without a joint test",
                "Pay for a deficit of links",
            ),
            (
                "eight exits and a shared matching give twelve walks for all turns",
                "RailBridge.CubicLinks.Shares.walks",
                "Two disjoint connectors in each cycle quotient suffice without a joint test",
                "Pay for a deficit of links",
            ),
            (
                "eight exits for the factors with the matching and twelve in each link quotient",
                "RailBridge.CubicLinks.eight_twelve",
                "Two disjoint connectors in each cycle quotient suffice without a joint test",
                "Pay for a deficit of links",
            ),
            (
                "six spanning trees on each cycle quotient without a simultaneous choice of trees",
                "RailBridge.CubicLinks.Shares.of_six",
                "Two disjoint connectors in each cycle quotient suffice without a joint test",
                "Pay for a deficit of links",
            ),
            (
                "two cubic graphs of minimum cut three with a joint link test and the protection bound",
                "RailBridge.CubicLinks.two_sides",
                "Two disjoint connectors in each cycle quotient suffice without a joint test",
                "Pay for a deficit of links",
            ),
            (
                "twelve walks with all turns for two cubic Kotzig graphs and an arbitrary perfect matching",
                "RailBridge.CubicLinks.two_blocks",
                "A joint repair budget gives an internal budget on each side of a cut",
                "Share the link budget",
            ),
            (
                "exact partition test for joint repairs on cubic blocks with exterior connectivity",
                "RailBridge.CubicLinks.Blocks.budget_iff",
                "A joint repair budget gives an internal budget on each side of a cut",
                "Share the link budget",
            ),
            (
                "the internal repair budget fails in each cubic block of order above four",
                "RailBridge.CubicLinks.Blocks.no_internal_budget",
                "A joint repair budget gives an internal budget on each side of a cut",
                "Share the link budget",
            ),
            (
                "network of cubic blocks with no cut vertex in the quotient",
                "RailBridge.CubicLinks.network",
                "A joint repair budget gives an internal budget on each side of a cut",
                "Share the link budget",
            ),
            (
                "three split prices on cubic blocks after exclusion of the link at the root",
                "RailBridge.CubicLinks.Blocks.split_prices",
                "A joint repair budget gives an internal budget on each side of a cut",
                "Share the link budget",
            ),
            (
                "twelve tours on a network of cubic Kotzig graphs",
                "RailBridge.CubicLinks.Blocks.tours",
                "A joint repair budget gives an internal budget on each side of a cut",
                "Share the link budget",
            ),
            (
                "protection of the star at a specified root for the sum of the three split prices",
                "RailBridge.CubicLinks.split_prices_of_protected",
                "A joint repair budget gives an internal budget on each side of a cut",
                "Share the link budget",
            ),
            (
                "what is the exact price to join two regions with internal repair budgets",
                "RailBridge.SixBlock.LabelBudget.join_iff",
                "Every proper coloring of a separated network meets the repair budget",
                "Share the repair budget",
            ),
            (
                "can six available links join two regions without a new color choice",
                "RailBridge.SixBlock.CanPay.six",
                "Every proper coloring of a separated network meets the repair budget",
                "Share the repair budget",
            ),
            (
                "can two protected links of different colors pay for a join with two other available links",
                "RailBridge.SixBlock.CanPay.join",
                "Every proper coloring of a separated network meets the repair budget",
                "Share the repair budget",
            ),
            (
                "twelve walks for all turns with no degree limit and only two available links in each triple",
                "RailBridge.SixBlock.triple_network",
                "Every proper coloring of a separated network meets the repair budget",
                "Share the repair budget",
            ),
            (
                "three links to earlier blocks with possibly different ends",
                "RailBridge.SixBlock.three_back",
                "Every proper coloring of a separated network meets the repair budget",
                "Share the repair budget",
            ),
            (
                "grow a simple dense subgraph by two links to earlier blocks with ends in one class",
                "RailBridge.SixBlock.core_growth",
                "Every proper coloring of a separated network meets the repair budget",
                "Share the repair budget",
            ),
            (
                "give each color at most half an even selection at each block simultaneously",
                "RailBridge.SixBlock.request_coloring",
                "Every proper coloring of a separated network meets the repair budget",
                "Share the repair budget",
            ),
            (
                "twelve walks for all turns across six links between regions with internal budgets",
                "RailBridge.SixBlock.six_link_join",
                "Every proper coloring of a separated network meets the repair budget",
                "Share the repair budget",
            ),
            (
                "twelve walks for all turns on a simple quotient with eight twelve and sixteen available links",
                "RailBridge.SixBlock.simple_links",
                "Two links of each color at every block suffice at minimum cut eight",
                "Control nested small cuts",
            ),
            (
                "balance any even selection of links at every connected block with one orientation",
                "RailBridge.SixBlock.boundary_groups",
                "Two links of each color at every block suffice at minimum cut eight",
                "Control nested small cuts",
            ),
            (
                "give different colors to two specified same class links at each block simultaneously",
                "RailBridge.SixBlock.same_class_links",
                "Two links of each color at every block suffice at minimum cut eight",
                "Control nested small cuts",
            ),
            (
                "can each end of a paid edge contribute a different price for disjoint repairs",
                "RailBridge.SixBlock.cut_shares",
                "Two links of each color at every block suffice at minimum cut eight",
                "Control nested small cuts",
            ),
            (
                "why do the three prices sum to at most twelve at one end of a link",
                "RailBridge.SixBlock.Spread.three_prices",
                "Two links of each color at every block suffice at minimum cut eight",
                "Control nested small cuts",
            ),
            (
                "weighted cut test for all turn quotas on a quotient with parallel edges",
                "RailBridge.SixBlock.LinkCuts.walks",
                "Two links of each color at every block suffice at minimum cut eight",
                "Control nested small cuts",
            ),
            (
                "lower bound on six repair ranks for a monochromatic partition of many parts",
                "RailBridge.SixBlock.monochrome_parts",
                "Two links of each color at every block suffice at minimum cut eight",
                "Control nested small cuts",
            ),
            (
                "twelve walks with all turn quotas on a network of blocks with three links at each selected adjacency",
                "RailBridge.SixBlock.triple_links",
                "Every proper coloring of a separated network meets the repair budget",
                "Allow sparse simple quotients",
            ),
            (
                "twelve tours for all path lengths with protected cap edges on separated blocks",
                "RailBridge.SixBlock.TwelveTurns.tours",
                "Every proper coloring of a separated network meets the repair budget",
                "Allow sparse simple quotients",
            ),
            (
                "simultaneously separate two parallel links by a proper coloring on every chosen adjacency",
                "RailBridge.SixBlock.LinkSelection.proper",
                "Every proper coloring of a separated network meets the repair budget",
                "Allow sparse simple quotients",
            ),
            (
                "can a balanced orientation extend twelve prescribed heads and twelve tails per separated block",
                "RailBridge.SixBlock.Ends.orient",
                "Every proper coloring of a separated network meets the repair budget",
                "Allow sparse simple quotients",
            ),
            (
                "protected internal edges for six factors after contraction to the quotient",
                "RailBridge.SixBlock.proper_lift",
                "Every proper coloring of a separated network meets the repair budget",
                "Allow sparse simple quotients",
            ),
            (
                "why can a monochromatic four edge cut fail the price test for six factors",
                "RailBridge.SixBlock.monochrome_price",
                "Every proper coloring of a separated network meets the repair budget",
                "Allow sparse simple quotients",
            ),
            (
                "twelve walks with quotas for all turns and the reserve from three binary lines",
                "RailBridge.SixBlock.reserve_turns",
                "Every proper coloring of a separated network meets the repair budget",
                "Allow sparse simple quotients",
            ),
            (
                "twelve sets of changes on one Euler circuit with a protected set of links",
                "RailBridge.SixBlock.TwelveTurns.changes",
                "Every proper coloring of a separated network meets the repair budget",
                "Allow sparse simple quotients",
            ),
            (
                "keep exact turn counts across a balanced four edge cut with two ends in each class",
                "RailBridge.FactorSwap.BalancedJoin.fits",
                "Equal root frequencies and two full rank tests suffice for a join",
                "Handle two balanced joins",
            ),
            (
                "delete two edges with four distinct ends and keep the remote comparison and internal repair budget",
                "RailBridge.FactorSwap.bipartite_exposed_pair",
                "Equal root frequencies and two full rank tests suffice for a join",
                "Handle two balanced joins",
            ),
            (
                "can a proper four edge coloring give two specified edges different colors in a bipartite quartic graph",
                "RailBridge.FactorSwap.separating_coloring",
                "Equal root frequencies and two full rank tests suffice for a join",
                "Handle two balanced joins",
            ),
            (
                "which bipartite pairing of the links respects the reference factor on a balanced shore",
                "RailBridge.FactorSwap.FourLinks.matching",
                "Equal root frequencies and two full rank tests suffice for a join",
                "Handle two balanced joins",
            ),
            (
                "can the four links pay for a missing color on a balanced cut",
                "RailBridge.FactorSwap.root_budget",
                "Equal root frequencies and two full rank tests suffice for a join",
                "Handle two balanced joins",
            ),
            (
                "one tour multiplier for all path lengths after repeated four edge joins",
                "RailBridge.FactorSwap.TenPieces.tours",
                "Equal root frequencies and two full rank tests suffice for a join",
                "Handle balanced four-edge cuts",
            ),
            (
                "preserve the exact quota of each marked turn through a tree of bipartite pieces",
                "RailBridge.FactorSwap.TenPieces.walks",
                "Equal root frequencies and two full rank tests suffice for a join",
                "Handle balanced four-edge cuts",
            ),
            (
                "four spare edges in the repair budget for prescribed turns from the fifth paid edge",
                "RailBridge.FactorSwap.turn_reserve",
                "Equal root frequencies and two full rank tests suffice for a join",
                "Handle balanced four-edge cuts",
            ),
            (
                "how many ports does the reference factor use at the contracted root by bipartite degree balance",
                "RailBridge.FactorSwap.TenPiece.root_two",
                "Equal root frequencies and two full rank tests suffice for a join",
                "Handle balanced four-edge cuts",
            ),
            (
                "join two lists with the same four state frequencies after root deletion",
                "RailBridge.FactorSwap.FitsTurns.splice",
                "Equal root frequencies and two full rank tests suffice for a join",
                "Handle balanced four-edge cuts",
            ),
            (
                "one distribution of changes for all prices on a tree of bipartite pieces after four edge joins",
                "RailBridge.FactorSwap.TenPieces.changes",
                "Equal root frequencies and two full rank tests suffice for a join",
                "Handle balanced four-edge cuts",
            ),
            (
                "arbitrary marked pair of incident edges at each vertex odd in two thirds of the walks",
                "RailBridge.FactorSwap.bipartite_turn_walks",
                "Independent changes at every vertex suffice",
                "Allow larger sides at cuts below ten",
            ),
            (
                "one list of changes on an Euler circuit for all nonnegative edge prices at 799/1200",
                "RailBridge.FactorSwap.common_changes",
                "Independent changes at every vertex suffice",
                "Allow larger sides at cuts below ten",
            ),
            (
                "tours for paths with zero or more steps save one over 1200 of the cap cost",
                "RailBridge.FactorSwap.rotation_tours",
                "Independent changes at every vertex suffice",
                "Allow larger sides at cuts below ten",
            ),
            (
                "both ways to pair the two factors at every vertex in one walk list",
                "RailBridge.FactorSwap.factor_turn_walks",
                "Independent changes at every vertex suffice",
                "Allow larger sides at cuts below ten",
            ),
            (
                "bound the cost of a prescribed factor pair by exits and girth",
                "RailBridge.FactorSwap.forced_pair",
                "Independent changes at every vertex suffice",
                "Allow larger sides at cuts below ten",
            ),
            (
                "expand a law on disconnected complementary pairs with the original link capacities",
                "RailBridge.CycleMixture.PairBudget.expand",
                "Each double edge accepts all four port colors",
                "Remove the internal response assumption",
            ),
            (
                "contract any partition of a connected graph and preserve the repair budget on each link",
                "RailBridge.CycleMixture.PairBudget.contract",
                "Each double edge accepts all four port colors",
                "Remove the internal response assumption",
            ),
            (
                "exact projection of admissible edge capacities onto the links of blocks with internal response",
                "RailBridge.CycleMixture.pair_budget_iff",
                "Each double edge accepts all four port colors",
                "Remove the internal response assumption",
            ),
            (
                "strict margin at every depth of repeated expansion with at most m internal edges per block",
                "RailBridge.CycleMixture.strict_expansion",
                "Each double edge accepts all four port colors",
                "Remove the internal response assumption",
            ),
            (
                "girth eight repeated expansion by blocks of up to 4072 internal edges",
                "RailBridge.CycleMixture.girth_eight_budget",
                "Each double edge accepts all four port colors",
                "Remove the internal response assumption",
            ),
            (
                "twelve tours for unequal blocks with unbounded numbers of ports and two closed spanning trails",
                "RailBridge.SixBlock.port_tours",
                "Two connected quotient colors suffice",
                "Remove the separated core",
            ),
            (
                "extend all even prescriptions at arbitrarily many ports with two exits per selected reserve city",
                "RailBridge.SixBlock.PortReserve.extend",
                "Two connected quotient colors suffice",
                "Remove the separated core",
            ),
            (
                "three disjoint reserves near a separated core for one common internal repair budget",
                "RailBridge.SixBlock.PortBlock.responds",
                "Two connected quotient colors suffice",
                "Remove the separated core",
            ),
            (
                "any specified city as sole exception to degree two on a four edge shore",
                "RailBridge.SixBlock.extend_four",
                "Two connected quotient colors suffice",
                "Remove the separated core",
            ),
            (
                "nine exits for each additional shore at girth eight with a proper coloring",
                "RailBridge.FactorSwap.nine_sum_tours",
                "The boundary sum at scale nine holds",
                "Allow four parts of width six",
            ),
            (
                "bipartite quartic graph where three shores with six exits cover the graph at girth eight",
                "RailBridge.FactorSwap.bipartite_nine_sum",
                "The boundary sum at scale nine holds",
                "Allow four parts of width six",
            ),
            (
                "nine connected spanning sets in the quotient with two uses of each link",
                "RailBridge.FactorSwap.nine_sum_of_blocks",
                "The boundary sum at scale nine holds",
                "Allow four parts of width six",
            ),
            (
                "tour bound from the total boundary of disjoint six edge shores at girth six",
                "RailBridge.FactorSwap.ten_sum_tours",
                "The boundary sum at scale ten holds",
                "Remove the boundary sum for arbitrary cyclic cuts",
            ),
            (
                "bipartite quartic graph with six edge cuts and a boundary sum for omitted vertices",
                "RailBridge.FactorSwap.bipartite_ten_sum",
                "The boundary sum at scale ten holds",
                "Remove the boundary sum for arbitrary cyclic cuts",
            ),
            (
                "five links for each additional part of a quotient partition give the boundary sum",
                "RailBridge.FactorSwap.ten_sum_of_blocks",
                "The boundary sum at scale ten holds",
                "Remove the boundary sum for arbitrary cyclic cuts",
            ),
            (
                "transfer disjoint shore bounds by strict majority projection of blocks",
                "RailBridge.FactorSwap.LocalCuts.transfer",
                "The boundary sum at scale ten holds",
                "Remove the boundary sum for arbitrary cyclic cuts",
            ),
            (
                "why two return paths of length five have a conflict of colors",
                "RailBridge.FactorSwap.Girth.two_returns",
                "The boundary sum at scale ten holds",
                "Remove the boundary sum for arbitrary cyclic cuts",
            ),
            (
                "mean price of seventeen units from joint six and ten cycle counts",
                "RailBridge.FactorSwap.Girth.return_fee",
                "The boundary sum at scale ten holds",
                "Remove the boundary sum for arbitrary cyclic cuts",
            ),
            (
                "tour bound for arbitrary eight edge cuts at girth eight with a proper edge coloring",
                "RailBridge.FactorSwap.girth_eight_tours",
                "Ten units cover the deficits of all disjoint shores",
                "Permit six-cycles with unrestricted eight-edge cuts",
            ),
            (
                "bipartite quartic graph of girth eight with unrestricted disjoint eight edge shores",
                "RailBridge.FactorSwap.bipartite_girth_eight",
                "Ten units cover the deficits of all disjoint shores",
                "Permit six-cycles with unrestricted eight-edge cuts",
            ),
            (
                "new return path length for a shortest cycle with one lost edge",
                "RailBridge.FactorSwap.Girth.return_length",
                "Ten units cover the deficits of all disjoint shores",
                "Permit six-cycles with unrestricted eight-edge cuts",
            ),
            (
                "conditional mean weight of the three pairs that omit the color of a specified edge",
                "RailBridge.FactorSwap.one_average",
                "Ten units cover the deficits of all disjoint shores",
                "Permit six-cycles with unrestricted eight-edge cuts",
            ),
            (
                "second extension of the groups at threshold two with added regions",
                "RailBridge.FactorSwap.extended_rank",
                "Ten units cover the deficits of all disjoint shores",
                "Permit six-cycles with unrestricted eight-edge cuts",
            ),
            (
                "one fixed proper coloring with long two color cycles at girth four",
                "RailBridge.FactorSwap.long_factor_tours",
                "Ten units cover the deficits of all disjoint shores",
                "Allow short two-color cycles",
            ),
            (
                "bipartite quartic graphs at girth ten with arbitrarily many disjoint shores with eight exits",
                "RailBridge.FactorSwap.bipartite_eight_cuts",
                "Ten units cover the deficits of all disjoint shores",
                "Allow short two-color cycles",
            ),
            (
                "merge groups with common component labels at four thresholds",
                "RailBridge.FactorSwap.label_rank",
                "Ten units cover the deficits of all disjoint shores",
                "Allow short two-color cycles",
            ),
            (
                "local charge of 54 for vertices that miss large parts",
                "RailBridge.FactorSwap.vertex_fee",
                "Ten units cover the deficits of all disjoint shores",
                "Allow short two-color cycles",
            ),
            (
                "joint count with one unit of discount on six rows at girth ten",
                "RailBridge.FactorSwap.ten_rows",
                "Ten units cover the deficits of all disjoint shores",
                "Allow short two-color cycles",
            ),
            (
                "strict tour bound for five disjoint cyclic shores with eight exits",
                "RailBridge.FactorSwap.five_shore_tours",
                "Ten units cover the deficits of all disjoint shores",
                "Permit six or more disjoint cyclic shores",
            ),
            (
                "bipartite quartic graphs of girth six with eight edge cuts of arbitrary depth and five disjoint shores",
                "RailBridge.FactorSwap.bipartite_five_shores",
                "Ten units cover the deficits of all disjoint shores",
                "Permit six or more disjoint cyclic shores",
            ),
            (
                "split a nested family with repetitions into disjoint layers by multiplicity",
                "RailBridge.FactorSwap.Nested.layers",
                "Ten units cover the deficits of all disjoint shores",
                "Permit six or more disjoint cyclic shores",
            ),
            (
                "total deficit at most ten for disjoint shores with eight exits",
                "RailBridge.FactorSwap.eight_packed",
                "Ten units cover the deficits of all disjoint shores",
                "Permit six or more disjoint cyclic shores",
            ),
            (
                "bipartite quartic graph tour bound from cut sizes alone with no girth condition",
                "RailBridge.FactorSwap.bipartite_cut_tours",
                "The shortest cycle frequency estimate suffices at girth eight",
                "Control cyclic shores",
            ),
            (
                "proper edge coloring with overlapping six cycles and crossing ten edge cuts",
                "RailBridge.FactorSwap.six_factor_tours",
                "The shortest cycle frequency estimate suffices at girth eight",
                "Control cyclic shores",
            ),
            (
                "joint count of components that meet large free parts in six factors",
                "RailBridge.FactorSwap.hits_bound",
                "The shortest cycle frequency estimate suffices at girth eight",
                "Control cyclic shores",
            ),
            (
                "probability of a cycle of length six or eight at one vertex",
                "RailBridge.FactorSwap.Girth.six_eight_count",
                "The shortest cycle frequency estimate suffices at girth eight",
                "Control cyclic shores",
            ),
            (
                "common repair allowance at all price levels with six color pairs",
                "RailBridge.FactorSwap.six_price",
                "The shortest cycle frequency estimate suffices at girth eight",
                "Control cyclic shores",
            ),
            (
                "strict tour bound for bipartite quartic graphs of girth ten with arbitrary ten edge cuts",
                "RailBridge.FactorSwap.bipartite_tours",
                "The exit count estimate suffices at minimum length ten",
                "Cover shorter cycles or larger six-edge shores",
            ),
            (
                "proper four coloring for a tour ratio of 4253 over 3190",
                "RailBridge.FactorSwap.proper_tours",
                "The exit count estimate suffices at minimum length ten",
                "Cover shorter cycles or larger six-edge shores",
            ),
            (
                "probability of a shortest cycle at a given vertex in a uniform proper edge coloring",
                "RailBridge.FactorSwap.Girth.frequency",
                "The shortest cycle frequency estimate suffices at girth eight",
                "Cover shorter cycles or larger six-edge shores",
            ),
            (
                "exchange two colors on a shortest cycle to make another cycle longer",
                "RailBridge.FactorSwap.Girth.exchange_longer",
                "The shortest cycle frequency estimate suffices at girth eight",
                "Cover shorter cycles or larger six-edge shores",
            ),
            (
                "two shortest cycles with a matching of common edges",
                "RailBridge.FactorSwap.Girth.common_eq",
                "The shortest cycle frequency estimate suffices at girth eight",
                "Cover shorter cycles or larger six-edge shores",
            ),
            (
                "six external cities by parity for a free part with ten exits",
                "RailBridge.FactorSwap.six_outside",
                "The exit count estimate suffices at minimum length ten",
                "Cover shorter cycles or larger six-edge shores",
            ),
            (
                "mean vertex weight for a distribution of complementary even factors",
                "RailBridge.FactorSwap.even_factor_tours",
                "The shortest cycle frequency estimate suffices at girth eight",
                "Cover shorter cycles or larger six-edge shores",
            ),
            (
                "mean weight seventeen over ninety at girth ten",
                "RailBridge.FactorSwap.Girth.mean_weight",
                "The shortest cycle frequency estimate suffices at girth eight",
                "Cover shorter cycles or larger six-edge shores",
            ),
            (
                "disjoint paths on four cities with each city an endpoint half the time",
                "PathMinimum.four_paths",
                "All cuts can pay for each merge of path blocks",
                "The connection cost",
            ),
            (
                "choose one city in each block with prescribed probabilities and pair them",
                "PathMinimum.selector_law",
                "All cuts can pay for each merge of path blocks",
                "The connection cost",
            ),
            (
                "fractional path cover rounding loss on three rails with exact edge frequencies",
                "RailBridge.Layers.fixed_iff_paths",
                "The additive allowance pays for disjoint paths from a fractional cover",
                "A low cost partition",
            ),
            (
                "partition a square number of cities into disjoint open paths of equal lengths",
                "RailBridge.Layers.metric_iff_paths",
                "An arbitrary cyclic cover multiplies the minimum tour cost",
                "A low cost partition",
            ),
            (
                "approximate tour bound with additive error per city for periodic integer distances",
                "RailBridge.Layers.metric_iff_sparse",
                "An arbitrary cyclic cover multiplies the minimum tour cost",
                "A low cost partition",
            ),
            (
                "a cyclic lift that repeats a strict cost gap without changing the denominator",
                "RailBridge.Layers.price_lower",
                "An arbitrary cyclic cover multiplies the minimum tour cost",
                "A low cost partition",
            ),
            (
                "a cubic line graph with a triangle or square at the root at arbitrary depth",
                "CutParityLaw.Triangles.root_parity_rule",
                "Independent bits off a marked root always give uniform child pairs",
                "The general degree block",
            ),
            (
                "opposite pair counts and cancellation on a strip of squares",
                "CutParityLaw.Triangles.opposite_count",
                "Independent bits off a marked root always give uniform child pairs",
                "The general degree block",
            ),
            (
                "repair cost for correlated marks on a cubic line graph",
                "CutParityLaw.Triangles.open_rank",
                "Independent bits off a marked root always give uniform child pairs",
                "The general degree block",
            ),
            (
                "two different root divisions with arbitrary child port orders",
                "CutParityLaw.PathPair.connector",
                "A Hamiltonian decomposition gives two divisions at each vertex",
                "A second boundary law",
            ),
            (
                "one Hamiltonian decomposition at the top of a tight cut hierarchy",
                "CutParityLaw.PathPair.terminalCutRule",
                "A Hamiltonian decomposition gives two divisions at each vertex",
                "A second boundary law",
            ),
            (
                "one realization of the quotient cuts at arbitrary depth",
                "CutParityLaw.Chosen.split_of_paths",
                "A Hamiltonian decomposition gives two divisions at each vertex",
                "A second boundary law",
            ),
            (
                "prescribed turns at children and the parity at the root",
                "CutParityLaw.PathPair.rule_of_turns",
                "Law A can hold at every vertex of every degree block",
                "A second boundary law",
            ),
            (
                "six samples with a rank bound on the four mixed samples",
                "CutParityLaw.PathPair.mixed_rank",
                "Law A can hold at every vertex of every degree block",
                "A second boundary law",
            ),
            (
                "path bundles on a cubic graph in arbitrary orders and unbounded widths",
                "RailBridge.Bundle.cubic_bundle_tours",
                "Law A can hold at every vertex of every degree block",
                "only one root division",
            ),
            (
                "substitution at a uniform pair of odd sides with two unrelated orders",
                "RailBridge.Bundle.UniformPairs.expand",
                "A fixed exterior division works for every order of two paths",
                "only one root division",
            ),
            (
                "binary matrix partitions into independent classes with prescribed binary sum",
                "RailBridge.Binary.pair_parity",
                "Law A can hold at every vertex of every degree block",
                "only one root division",
            ),
            (
                "exchange between two spanning trees preserving degree parity",
                "RailBridge.Binary.tree_exchange",
                "A fixed exterior division works for every order of two paths",
                "only one root division",
            ),
            (
                "adjacent square port pairs and unequal path lengths in a chain",
                "RailBridge.Subdivision.adjacent_square_weighted_price",
                "The triangle replacement test works in each square port order",
                "square inside one piece",
            ),
            (
                "why does the order of square ports limit single passage to 26/27",
                "RailBridge.Subdivision.adjacent_square_bound",
                "The triangle replacement test works in each square port order",
                "square inside one piece",
            ),
            (
                "why do two squares with shared paths limit single passage to 20/21",
                "RailBridge.Subdivision.square_run_rank",
                "Separate prices at squares suffice with shared paths",
                "a region with a different structure",
            ),
            (
                "allocate intact path capacity in a run of consecutive squares",
                "RailBridge.Subdivision.square_chain_allocation",
                "Separate prices at squares suffice with shared paths",
                "a region with a different structure",
            ),
            (
                "why is there no fixed number of squares for exact replacement of a chain",
                "RailBridge.Subdivision.square_chain_gap",
                "Separate prices at squares suffice with shared paths",
                "a region with a different structure",
            ),
            (
                "six connected selections in pairs on representative sides of long cycles",
                "RailBridge.CapWord.representative_pairs_iff",
                "The contraction rules can start on each collection of four squares",
                "four words with no parallel sides",
            ),
            (
                "triangulation and five labels in each block after contractions",
                "RailBridge.CapWord.representative_pairs_iff",
                "The contraction rules can start on each collection of four squares",
                "four words with no parallel sides",
            ),
            (
                "sharp frequency of single passage through a region of triangles with two terminals",
                "RailBridge.Paired.parity_interval_iff",
                "Short paths suffice for single passage in each row",
                "one square",
            ),
            (
                "deletion from two-edge cuts between two terminals preserves connectivity",
                "RailBridge.Uniform.terminal_deletions",
                "Short paths suffice for single passage in each row",
                "one square",
            ),
            (
                "prescribed odd degree vertices and edge probabilities between one third and two thirds",
                "RailBridge.Paired.parity_interval_iff",
                "Short paths suffice for single passage in each row",
                "one square",
            ),
            (
                "three pentagons with triangles and four vertices after contraction",
                "12k walks from 3k retained rows for three caps",
                "Fixed path parities suffice on four pentagons",
                "change of path parities",
            ),
            (
                "integral repair for two pentagons gives 12k walks from 3k retained rows",
                "RailBridge.CapWord.Pair.tours",
                "Independent fair choices suffice for each matching distribution on three pentagons",
                "joint distribution of sides",
            ),
            (
                "four squares and eight triangles with a flow but no three walks",
                "RailBridge.CapWord.Necklace.obstruction",
                "A flow suffices for three walks on four squares with triangles",
                "odd passage",
            ),
            (
                "separate flows in a mixture of rows on a chain of squares",
                "RailBridge.CapWord.Necklace.no_flow_mixture",
                "A flow suffices for three walks on four squares with triangles",
                "odd passage",
            ),
            (
                "three prescribed sides per group of cycles in spanning trees",
                "RailBridge.CapWord.Klein.walks_of_requests",
                "A flow suffices for three walks on four squares with triangles",
                "odd passage",
            ),
            (
                "two bit flow for three short cycles and triangles",
                "three walks by a written proof with an exact check",
                "A flow suffices for three walks on four squares with triangles",
                "odd passage",
            ),
            (
                "when does a two-bit flow give three exact walks on two short cycles",
                "RailBridge.CapWord.Pair.three_walks_iff",
                "A pair of pentagons with triangles always admits three walks",
                "choice of flow",
            ),
            (
                "three walks for two pentagons alone in arbitrary port order",
                "RailBridge.CapWord.two_pentagons_three",
                "Three walks require three retained rows",
                "choice of flow",
            ),
            (
                "translate colors on two short words to connect all three rows",
                "RailBridge.CapWord.Klein.connect",
                "Three walks require three retained rows",
                "choice of flow",
            ),
            (
                "two pentagons with a shared vertex and paths of zero length",
                "RailBridge.CapWord.two_pentagon_tours",
                "Fixed path parities suffice on four pentagons",
                "joint distribution of sides",
            ),
            (
                "fixed number of tours for two pentagons and triangles for all path lengths",
                "RailBridge.CapWord.two_pentagon_tours",
                "Independent fair choices suffice for each matching distribution on three pentagons",
                "joint distribution of sides",
            ),
            (
                "two short words with different binary boundaries after contraction",
                "RailBridge.CapWord.two_word_deficit",
                "Fixed path parities suffice on four pentagons",
                "joint distribution of sides",
            ),
            (
                "component deficit after contraction for two pentagons and triangles",
                "RailBridge.CapWord.two_word_deficit",
                "Independent fair choices suffice for each matching distribution on three pentagons",
                "joint distribution of sides",
            ),
            (
                "exact metric factor for unequal rail lengths in triangle expansions",
                "RailBridge.Subdivision.triangle_arm_iff",
                "All triangle centers can stay active at the optimum",
                "connector probabilities",
            ),
            (
                "mandatory visits to triangle centers and gaps on arms",
                "RailBridge.Subdivision.TriangleArmLaw.tours",
                "All triangle centers can stay active at the optimum",
                "connector probabilities",
            ),
            (
                "one cover for all Tait extensions of a peripheral flip",
                "RailBridge.CycleClasses.peripheral_pieces",
                "A shared coordinate on each piece suffices",
                "one peripheral flip",
            ),
            (
                "even exterior path and a pair of Tait colorings",
                "RailBridge.CycleClasses.tait_arc_obstruction",
                "One Kempe class gives a cover for each pair",
                "one peripheral flip",
            ),
            (
                "second bit on an arc of a peripheral cycle",
                "RailBridge.CycleClasses.arc_balance",
                "One Kempe class gives a cover for each pair",
                "one peripheral flip",
            ),
            (
                "contract short cycles without changing the number of walks",
                "RailBridge.Join.short_cycle_quotient_iff",
                "Fixed quotient walks lift with square loads of two thirds",
                "choice of exterior walks",
            ),
            (
                "three walks from three disjoint spanning trees on the quotient",
                "RailBridge.Join.three_with_short_cycles",
                "Fixed quotient walks lift with square loads of two thirds",
                "choice of exterior walks",
            ),
            (
                "Hall condition for omissions on a cycle",
                "RailBridge.Join.cycle_omissions_iff",
                "Internal parity correction at mean one extends to hexagons",
                "choice of exterior walks",
            ),
            (
                "simultaneous parity correction on pentagons",
                "RailBridge.Join.short_cycle_loads",
                "Internal parity correction at mean one extends to hexagons",
                "choice of exterior walks",
            ),
            (
                "Hamiltonian support with a complement of squares and one costly step in four",
                "RailBridge.Join.half_iff_square_complement",
                "A fixed positive fraction can follow the specified cycle",
                "unrestricted distribution",
            ),
            (
                "edge budgets with prescribed copies of the Hamiltonian cycle",
                "RailBridge.Join.prescribed_cycle_iff",
                "A fixed positive fraction can follow the specified cycle",
                "unrestricted distribution",
            ),
            (
                "four disjoint repairs that avoid two triangles",
                "CutParityLaw.Triangles.four_triangle_repairs",
                "One law works for all port orders on a cubic line graph",
                "specified root remains open",
            ),
            (
                "strict metric bound for arbitrary ports on cubic line graphs",
                "CutParityLaw.Triangles.protected_triangle_law",
                "One law works for all port orders on a cubic line graph",
                "specified root remains open",
            ),
            (
                "odd degree edge sets with probabilities below two fifths",
                "RailBridge.Subdivision.matching_rigidity",
                "Five fixed tours always suffice",
                "double cover remains open",
            ),
            (
                "local tester parity and compatible triangles",
                "RailBridge.CycleClasses.local_parity",
                "Symmetric differences of one cycle double cover suffice",
                "joint choice",
            ),
            (
                "two cycle double covers with a joint Hamming distance bound",
                "RailBridge.CycleClasses.cubic_iff_paired",
                "Symmetric differences of one cycle double cover suffice",
                "joint choice",
            ),
            (
                "count the four remaining rows for two prescribed perfect matchings",
                "RailBridge.CubicSigns.completion_count",
                "Two individually extendible matchings extend together",
                "choice of an extendible pair",
            ),
            (
                "even signs on a cubic flow from translations at the vertices",
                "RailBridge.CubicSigns.signs_iff",
                "Two individually extendible matchings extend together",
                "choice of an extendible pair",
            ),
            (
                "four bit flows and planarity of cubic graphs",
                "RailBridge.CycleClasses.four_bit_theta",
                "One cycle double cover generates each specified matching list",
                "six matchings",
            ),
            (
                "completion of a flow off a connected subgraph with a correction in the exterior",
                "RailBridge.Binary.complete_off_core",
                "One cycle double cover generates each specified matching list",
                "six matchings",
            ),
            (
                "product of the six permutation signs of matchings from one cycle double cover",
                "RailBridge.CycleClasses.matching_signs",
                "Positive permutation sign guarantees generation",
                "two three-edge-colorings",
            ),
            (
                "eight even classes from a prescribed three bit flow",
                "RailBridge.CycleClasses.realize",
                "Symmetric differences of one cycle double cover suffice",
                "joint choice",
            ),
            (
                "fixed list lengths for split pairs on a subcubic link graph",
                "RailBridge.Signs.fixed_comparisons",
                "Three subsets suffice for each price table",
                "cuts of size two",
            ),
            (
                "signed comparisons on a graph of degeneracy two",
                "RailBridge.Signs.signed_comparisons",
                "Two independent sets of signed binary forms suffice",
                "cuts of size two",
            ),
            (
                "prescribed distances to two centers with even offsets",
                "RailBridge.Signs.extend_word",
                "Two independent sets of signed binary forms suffice",
                "cuts of size two",
            ),
            (
                "selected pairs between free groups with minimum cut three",
                "RailBridge.Pairs.selected_three_price",
                "Three subsets suffice for each price table",
                "cuts of size two",
            ),
            (
                "alternating colors split pairs on two edge cuts",
                "RailBridge.Pairs.selected_pair_price",
                "Three subsets suffice for each price table",
                "cuts of size two",
            ),
            (
                "three fees on a bridgeless link graph",
                "RailBridge.Pairs.three_fees",
                "Three subsets suffice for each price table",
                "cuts of size two",
            ),
            (
                "prescribed sums on pairs with one local circuit in each group",
                "RailBridge.Pairs.Doubled.three_iff",
                "Three subsets suffice for each price table",
                "cuts of size two",
            ),
            (
                "eighteen fixed tours from three disjoint spanning trees after contraction",
                "RailBridge.Chords.three_tree_tours",
                "Three subsets suffice for each price table",
                "joint distribution",
            ),
            (
                "eleven eighteenths at minimum cut six after contraction of free edges",
                "RailBridge.Chords.six_cut_price",
                "Three subsets suffice for each price table",
                "joint distribution",
            ),
            (
                "one tree for the repair of six colors",
                "RailBridge.Paired.six_color_repairs",
                "Three subsets suffice for each price table",
                "joint distribution",
            ),
            (
                "cheaper color on one Euler circuit with doubled connectors",
                "RailBridge.Chords.half_integral_iff_cheaper",
                "Independent changes at every vertex suffice",
                "joint distribution",
            ),
            (
                "change color at both visits with probability two thirds",
                "RailBridge.Chords.exact_ports_iff_cheaper",
                "Independent changes at every vertex suffice",
                "joint distribution",
            ),
            (
                "odd incidence at all ports with exact probability two thirds",
                "RailBridge.Subdivision.parity_cut_iff_exact_ports",
                "Exact equality can replace the connected parity-cut bounds",
                "without repeated edges",
            ),
            (
                "one triangle tests equality at a specified label",
                "RailBridge.Subdivision.Insertion.split_iff_exact",
                "Exact equality can replace the connected parity-cut bounds",
                "without repeated edges",
            ),
            (
                "one admissible orientation for each half integral point",
                "FractionalCuts.half_integral_projection",
                "Three tours suffice for integral triples",
                "one admissible orientation",
            ),
            (
                "exact tour packing to a walk budget",
                "FractionalCuts.Packed.walk_budget",
                "Three tours suffice for integral triples",
                "one admissible orientation",
            ),
            (
                "one triangle and an odd cycle with a free matching",
                "RailBridge.Subdivision.half_bound_iff_two_cycles",
                "A half-integral optimum always admits",
                "every placement of the matching",
            ),
            (
                "unique half integral optimum with a strict gap",
                "RailBridge.Subdivision.two_cycle_optimum_gap",
                "A half-integral optimum always admits",
                "every placement of the matching",
            ),
            (
                "one orientation on two odd cycles at length two",
                "RailBridge.parity_cut_iff_one_orientation",
                "One whole alternating color",
                "without repeated edges",
            ),
            (
                "doubled edges force opposite arcs",
                "FractionalCuts.mutual_forced",
                "One whole alternating color",
                "without repeated edges",
            ),
            (
                "two distinct Hamilton cycles",
                "FundamentalMatch.metric_iff_two_cycles",
                "Fixed arm proportions",
                "mixture of tours",
            ),
            (
                "tree distribution minimum parity correction",
                "FractionalCuts.terminal_join",
                "A uniform spanning tree",
                "conditional join costs",
            ),
            (
                "six correlated trees with half marginals and uniform root pairs",
                "CutParityLaw.Six.cycle_tree_law",
                "Shared capacities suffice for the fixed maximum entropy law",
                "blocks without two spanning paths",
            ),
            (
                "partition the joins of six trees at nested cuts",
                "CutParityLaw.Six.Top.correlated",
                "Three walks always suffice",
                "conditional join costs",
            ),
            (
                "one prescribed path in a third of the initial trees",
                "CutParityLaw.Six.rooted_list_iff",
                "The four-edge test alone",
                "without a spanning path",
            ),
            (
                "six edge cut test for a path with half marginals",
                "CutParityLaw.Six.LeavesTwo.rooted_list",
                "The four-edge test alone",
                "at most one quarter",
            ),
            (
                "one spanning path with disconnected complement and a root edge omission",
                "CutParityLaw.Six.LeavesTwo.three_tours",
                "Three walks always suffice",
                "fractional extreme points",
            ),
            (
                "separate overlapping paths give three boundary laws",
                "CutParityLaw.Six.shore_of_paths",
                "The four-edge test alone",
                "without a spanning path",
            ),
            (
                "a short spanning trail that visits one vertex twice",
                "CutParityLaw.Six.short_visit",
                "The reserve can always avoid two repeated vertices",
                "disconnect the reserve",
            ),
            (
                "exchange two rows at a repeated child",
                "CutParityLaw.Six.child_pair",
                "The reserve can always avoid two repeated vertices",
                "general blocks",
            ),
            (
                "six pairs through nested cuts with a short trail per pair",
                "CutParityLaw.Six.visit_block",
                "The reserve can always avoid two repeated vertices",
                "general blocks",
            ),
            (
                "substitution along a single path through the children",
                "CutParityLaw.Six.Starts.split",
                "Three walks always suffice",
                "incompatible division",
            ),
            (
                "three fixed tours that save twice the cost of a positive edge",
                "CutParityLaw.Six.cycle_three_tours",
                "Three walks always suffice",
                "incompatible division",
            ),
            (
                "omit one root edge and use every other copy twice",
                "CutParityLaw.Six.TripleRows.omit_edge",
                "Three walks always suffice",
                "More than three rows",
            ),
            (
                "one decomposition at an internal split with an odd number of children",
                "CutParityLaw.Six.TrianglesAt.split",
                "A Hamiltonian decomposition gives two divisions",
                "incompatible division",
            ),
            (
                "three pairs on three pins and the sum of child turns",
                "CutParityLaw.Six.join_triples",
                "Law A can hold at every vertex",
                "incompatible division",
            ),
            (
                "maximum entropy with shared edge capacities for tight cut prices",
                "CutLaw.reflection_prices",
                "Shared capacities suffice for the fixed maximum entropy law",
                "full adaptive optimum",
            ),
            (
                "affine prices on tight cuts after a tree sample",
                "CutLaw.reflection_prices",
                "individual tight cut estimate extends to quadratic prices",
                "full adaptive optimum",
            ),
            (
                "observe one edge to price an odd cut",
                "CutLaw.observed_prices",
                "Two edge observations",
                "full adaptive optimum",
            ),
            (
                "quadratic deviation of the tight cut count",
                "CutLaw.Trials.quadratic",
                "7/9",
                "full adaptive optimum",
            ),
            (
                "a Hamiltonian alternating color and a tree of cycles",
                "RailBridge.Subdivision.Triangles.three_of_tree",
                "One whole alternating color",
                "without repeats",
            ),
            (
                "mean of two opposite projections with doubled connectors",
                "RailBridge.Subdivision.Triangles.BridgeSplit.in_hull",
                "Every row can meet every port",
                "omit a port",
            ),
            (
                "product test for two complementary choices",
                "RailBridge.two_price_factors",
                "Every row can meet every port",
                "omit a port",
            ),
            (
                "simple split for short caps",
                "RailBridge.Subdivision.Triangles.hull_of_short_caps",
                "One whole alternating color",
                "without repeats",
            ),
            (
                "connected parity cuts on a single Euler circuit",
                "RailBridge.parity_cut_iff_single_tours",
                "One whole alternating color",
                "complement must stay connected",
            ),
            (
                "packing integral triples with odd multipliers",
                "FractionalCuts.cubic_triple_packing",
                "Three tours suffice",
                "positive multiplier",
            ),
            (
                "strict hierarchy gaps above four thirds",
                "SymmetricLimits.four_thirds_iff_no_shared",
                "A fast exact algorithm",
                "strict violation",
            ),
        ]
        with closing(sqlite3.connect(":memory:")) as source:
            library.index_guides(source, [(library.LITERATURE, library.LITERATURE.read_text())])
            brief.add_records(source)
            for query, theorem, obstruction, missing in queries:
                for db, indexed in ((source, False), (self.db, True)):
                    with self.subTest(query=query, indexed=indexed):
                        title, basis = brief.choose(db, query, indexed)
                        self.assertIsNotNone(title)
                        with patch.object(brief, "recent"), redirect_stdout(io.StringIO()) as output:
                            brief.show(db, "brief", query, indexed, title, basis)
                        body = output.getvalue()
                        self.assertIn(theorem, body)
                        self.assertIn(obstruction, body)
                        self.assertIn(missing, body.partition("\nOpen\n")[2].partition("\nProofs\n")[0])

    def test_ambiguous_name(self):
        self.assertEqual(brief.choose(self.db, "four_thirds", True), (None, None))
        with redirect_stdout(io.StringIO()) as output:
            brief.find(self.db, "four_thirds")
        self.assertIn("Graft.four_thirds", output.getvalue())
        self.assertIn("Spine.four_thirds", output.getvalue())
        with redirect_stdout(io.StringIO()) as output:
            brief.find(self.db, "main")
        self.assertIn("Multiple declarations", output.getvalue())
        self.assertEqual(output.getvalue().count("- main ("), 3)

    def test_file_in_a_different_checkout(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            file = root / "FreeStarPairs.lean"
            with (
                patch.object(sys, "argv", ["brief.py", str(file)]),
                patch.object(brief, "worktrees", return_value={root: "HEAD"}),
                redirect_stdout(io.StringIO()) as output,
                redirect_stderr(io.StringIO()) as errors,
            ):
                brief.main()
            self.assertIn("different checkout", errors.getvalue())
            self.assertIn("isolated_repair", output.getvalue())

    def test_other_sections(self):
        guide = """# Two specified deletions

## An application

[Projection](TripleProjection.lean)

## An unrelated result
"""
        with (
            patch.object(
                brief.subprocess, "check_output", side_effect=["new\n", "Elsewhere.md\0", guide]
            ),
            redirect_stdout(io.StringIO()) as output,
        ):
            brief.other_sections(
                self.db,
                {Path("other"): "new"},
                "Triple projections and tour membership",
                ["TripleProjection.lean"],
            )
        self.assertIn("Two specified deletions", output.getvalue())
        self.assertIn("An application", output.getvalue())
        self.assertNotIn("unrelated result", output.getvalue())
        self.assertIsNone(
            self.db.execute("SELECT ref FROM sections WHERE ref LIKE 'Elsewhere.md#%'").fetchone()
        )

    def test_guide_lookup_before_the_lean_build(self):
        with closing(sqlite3.connect(":memory:")) as db:
            guide = "# Two specified deletions\n\nApply matroid intersection.\n\n## A different result\n"
            library.index_guides(db, [(Path("Notes.md"), guide)])
            for phrase in (
                "two specified deletions",
                "two prescribed deletions",
                "matroid intersection",
            ):
                self.assertEqual(brief.guide_section(db, phrase)[0], "Two specified deletions")
        heading = "Two prescribed pairs and the trace bound"
        self.assertEqual(brief.guide_section(self.db, heading)[0], heading)
        self.assertIsNone(brief.guide_section(self.db, "four thirds"))

    def test_incomplete_guides_cannot_replace_the_index(self):
        modules, _, digest = library.sources()
        with tempfile.TemporaryDirectory(dir=library.INDEX.parent) as folder:
            previous = Path(folder) / "index.sqlite"
            previous.hardlink_to(library.INDEX)
            with (
                patch.object(library, "INDEX", previous),
                patch.object(
                    library, "extract", side_effect=AssertionError("The Lean data is current.")
                ),
                self.assertRaisesRegex(ValueError, "Missing research references"),
            ):
                library.build(modules, [library.LITERATURE], digest, brief.add_contexts)
            self.assertTrue(previous.samefile(library.INDEX))

    def test_terminology(self):
        for phrase, title in {
            "K₅": "Joint repair budget",
            "λ(2 − 3d)": "One comparison after removal",
            "⅙ repair": "Joint repair budget",
            "ap and aq agree": "Binary changes with a fixed repair",
            "all incoming edges on a seven cycle": "Connectivity in a degree block",
            "Wang two Hamiltonian cycles": "Metric four thirds",
            "Wang partition criterion": "Joint repair budget",
            "two prescribed deletions": "Triple projections and tour membership",
            "one deletion with specified centers": "Triple projections and tour membership",
            "Kurz": "Half-integral four thirds",
            "Kurz modular gluing": "Half-integral four thirds",
            "composition across four-edge cuts": "Half-integral four thirds",
            "4-edge cut": "Half-integral four thirds",
            "four boundary edges": "Half-integral four thirds",
            "six boundary edges": "Composition across six-edge cuts",
            "6-edge cut": "Composition across six-edge cuts",
            "cut hierarchy": "Connectivity in a degree block",
            "4/3": "Metric four thirds",
            "Unknown.lean": None,
            "": None,
        }.items():
            with self.subTest(phrase=phrase):
                self.assertEqual(brief.choose(self.db, phrase, True)[0], title)

    def test_questions(self):
        queries = [
            [
                "Exact factor for triangle expansions",
                "inactive triangle centers",
                "variable rail lengths with triangle caps",
                "strict metric factor on half triangle points",
            ],
            [
                "Metric four thirds",
                "shortcut weights",
                "arbitrary real Held Karp bound",
                "is a fixed arm proportion too expensive",
            ],
            [
                "Half-integral four thirds",
                "half integral four thirds",
                "quartic multigraph tour bound",
                "reduction for half edges",
            ],
            [
                "Metric bound on two odd cycles",
                "two odd cycles and a zero cost matching",
                "zero cost matching",
            ],
            [
                "One orientation on two odd cycles",
                "can the cycle directions change in an admissible orientation",
                "path length two and connected parity cuts",
            ],
            [
                "Root price inequalities",
                "root price inequalities",
                "admissible split sum and median",
                "fifteen abstract joins",
            ],
            [
                "One comparison after removal",
                "price of a prescribed comparison",
                "the surcharge for different colors after splitting off a vertex",
                "make the two new edges differ",
            ],
            [
                "Binary changes with a fixed repair",
                "free star pairs",
                "common detecting label",
                "even recoloring with fixed root bits",
            ],
            [
                "Joint repair budget",
                "joint repair optimization",
                "can a mixture of omissions meet one sixth",
                "price levels and optimal repair frequencies",
            ],
            [
                "Tour mixtures for arbitrary cap cycles",
                "odd incidence at each port",
                "cap cycles and the simple split law",
            ],
            [
                "Composition across six-edge cuts",
                "six-edge cut",
                "how many interiors cover all exterior boundary colors",
                "join shores with six ports",
            ],
            [
                "Triple projections and tour membership",
                "triple projection and tour hull",
                "is the projected tensor a mixture of Hamiltonian cycles",
                "matroid intersection for triple marginals",
            ],
            [
                "Tours for integral triples",
                "unit triples",
                "one edge per triangle in each of three tours",
                "permutation layers",
            ],
            [
                "First Chvátal–Gomory closure",
                "first CG closure",
                "integer objective rounding",
                "arbitrary multiplier denominators",
            ],
            [
                "Half-integral faces and tight shores",
                "half integral face midpoint",
                "unit edges inside tight shores",
                "must a grid optimum be an extreme point",
            ],
            [
                "Tight chains and contacts",
                "tight chains",
                "opposite contacts at a branch",
                "ordered blocks and two arms",
            ],
            [
                "Fixed tours and matching covers",
                "Berge Fulkerson",
                "how many fixed tours work for all costs",
                "six perfect matchings on a cubic graph",
            ],
            [
                "Exclusion of persistent hierarchy gaps",
                "Pelleriti and Pokutta",
                "how long do Sherali Adams gaps survive",
                "exponential semidefinite lift size",
            ],
            [
                "Two cycle double covers",
                "cycle double cover conjecture",
                "Kintali",
                "arXiv 2607.14140",
                "prescribed three bit flow",
                "symmetric differences of eight classes",
            ],
            [
                "Extension of two prescribed perfect matchings",
                "prescribed pair of perfect matchings",
                "one common edge and one difference circuit",
                "signed corner colorings",
            ],
            [
                "Four-bit flows and planarity",
                "a peripheral theta in a nonplanar cubic graph",
                "four bit flow without zero edges",
                "nine balanced matchings and planarity",
            ],
            [
                "Tait colorings and peripheral flips",
                "Kempe switches on a cubic graph",
                "relative permutations in a Tait coloring pair",
                "parity of pieces for a peripheral flip",
            ],
            [
                "Signs of six matchings",
                "Pfaffian sign test for cubic bipartite graphs",
                "which lists of six have positive permutation product",
                "alternating cycle in a Heawood brace",
            ],
            [
                "Walks after contraction of short cycles",
                "exterior budgets on quotient walks",
                "contract squares and pentagons",
                "omission requests on cycle edges",
            ],
            [
                "A Hamiltonian cycle and a complement of squares",
                "Hamiltonian quartic graph with square complement",
                "prescribed fraction of a Hamiltonian cycle",
                "eight vertex expansion and fixed walk counts",
            ],
            [
                "Sharp metric strength of inequalities",
                "Goemans metric strength",
                "sharp ratio for clique trees",
                "worst case for valid inequalities",
            ],
            [
                "Short fractional cycles",
                "square points",
                "half valued triangles and one pentagon",
                "two pentagons and triangles",
                "several pentagons",
            ],
            [
                "Separators and fractional Hamiltonicity",
                "toughness two",
                "separator condition for a fractional Hamiltonian cycle",
                "independent set neighborhoods",
            ],
            [
                "Connectivity in a degree block",
                "mixed cut hierarchies",
                "Peng and Wu",
                "connect the children in a degree quotient",
            ],
            [
                "Protected ports on cubic line graphs",
                "two disjoint connections after two edge deletions",
                "protected label on a bridgeless cubic multigraph",
            ],
        ]
        for title, *phrases in queries:
            for phrase in [title, *phrases]:
                with self.subTest(phrase=phrase):
                    self.assertEqual(brief.choose(self.db, phrase, True)[0], title)


if __name__ == "__main__":
    unittest.main()
