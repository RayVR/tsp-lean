# /// script
# requires-python = ">=3.13"
# dependencies = [
#     "markdown-it-py>=4.4.0",
#     "mdit-py-plugins>=0.8.0",
#     "networkx>=3.7",
# ]
# ///

"""Give a research assignment its mathematical context."""

import argparse
import os
import re
import sqlite3
import subprocess
import sys
import tomllib
import unicodedata
from contextlib import closing
from itertools import pairwise
from pathlib import Path
from urllib.parse import urldefrag

import library


def render(title, q, limits, literature):
    """Keep the same mathematical brief for all assignments on one question."""
    lines = [f"# {title}", q["goal"], "", "Known", q["known"], "", "Open", q["missing"], "", "Proofs"]
    for path, name, reason in q["proofs"]:
        lines.append(f"- {name} ({path})  {reason}")
    path, name, reason = q["analogy"]
    lines += ["", "Same technique", f"- {name} ({path})  {reason}", "", "Limits"]
    for claim in q["limits"]:
        item = limits[claim]
        lines += [
            f"- {item['status']} — {claim}",
            f"  {item['assumptions']} {item['failure']}",
            f"  {item['remains']}",
            f"  {item['evidence']} · {item['witness']}",
        ]
    lines += ["", "Next test", q["test"], "", " · ".join(q["techniques"]), q["guide"]]
    if literature:
        lines += ["", "Before publication"]
        lines.extend(f"- {name} ({ref})" for name, ref in literature)
    return "\n".join(lines)


def add_records(db):
    """Load the maintained results, questions, counterexamples and their mathematical relations."""
    with library.RECORDS.open("rb") as file:
        records = tomllib.load(file)
    limits = records["obstructions"]
    db.executescript("""
        CREATE TABLE questions(title TEXT PRIMARY KEY, guide TEXT, goal TEXT, known TEXT,
            missing TEXT, test TEXT, techniques TEXT, brief TEXT);
        CREATE TABLE proofs(title TEXT, path TEXT, name TEXT, role TEXT, analogy INTEGER);
        CREATE TABLE obstructions(claim TEXT PRIMARY KEY, status TEXT, assumptions TEXT,
            witness TEXT, failure TEXT, remains TEXT, techniques TEXT, evidence TEXT, theorem TEXT);
        CREATE TABLE relations(title TEXT, subject TEXT, relation TEXT, object TEXT, evidence TEXT);
        CREATE VIRTUAL TABLE topics USING fts5(title, terms, techniques, limits, scope,
            tokenize='porter unicode61');
    """)
    for claim, item in limits.items():
        db.execute(
            """INSERT INTO obstructions VALUES
            (:claim,:status,:assumptions,:witness,:failure,:remains,:techniques,:evidence,:theorem)""",
            {"theorem": None, **item, "claim": claim, "techniques": ", ".join(item["techniques"])},
        )
    for title, q in records["questions"].items():
        edges = []
        for path, name, reason in [*q["proofs"], q["analogy"]]:
            db.execute(
                "INSERT INTO proofs VALUES (?,?,?,?,?)",
                (title, path, name, reason, int(name == q["analogy"][1])),
            )
            edges.append((name, "proves", reason, path))
        literature = db.execute(
            """
            SELECT DISTINCT s.title,s.ref FROM sections s JOIN mentions m USING(ref)
            JOIN proofs p USING(path) WHERE p.title=? AND s.ref LIKE ? ORDER BY s.title
        """,
            (title, f"{library.LITERATURE}#%"),
        ).fetchall()
        brief = render(title, q, limits, literature)
        db.execute(
            "INSERT INTO questions VALUES (?,?,?,?,?,?,?,?)",
            (
                title,
                q["guide"],
                q["goal"],
                q["known"],
                q["missing"],
                q["test"],
                ", ".join(q["techniques"]),
                brief,
            ),
        )
        db.execute(
            "INSERT INTO topics VALUES (?,?,?,?,?)",
            (
                title,
                q["terms"],
                " ".join(q["techniques"]),
                " ".join(q["limits"]),
                unicodedata.normalize("NFKC", brief),
            ),
        )
        edges.append((q["proofs"][0][1], "uses the same technique", q["analogy"][1], q["analogy"][2]))
        for key, relation in [("reduces", "reduces to"), ("generalizes", "generalizes")]:
            for other in q.get(key, []):
                if other not in records["questions"]:
                    raise ValueError(f"Unknown question {other}")
                edges.append((title, relation, other, q["guide"]))
        for claim in q["limits"]:
            item = limits[claim]
            edges.append((item.get("theorem", item["witness"]), "refutes", claim, item["witness"]))
        db.executemany("INSERT INTO relations VALUES (?,?,?,?,?)", ((title, *edge) for edge in edges))


def add_contexts(db):
    """Connect each brief to its guides and proofs in the index.

    The database must contain the Lean data and guide sections. Raise ValueError
    for a missing reference before the new index replaces the previous index.
    """
    add_records(db)
    missing = db.execute("""
        SELECT p.name FROM proofs p LEFT JOIN declarations d USING(path,name) WHERE d.name IS NULL
        UNION SELECT theorem FROM obstructions WHERE theorem IS NOT NULL
              AND theorem NOT IN (SELECT name FROM declarations)
        UNION SELECT guide FROM questions WHERE guide NOT IN (SELECT ref FROM sections)
        UNION SELECT witness FROM obstructions WHERE witness NOT IN (SELECT ref FROM sections)
    """).fetchall()
    if missing:
        raise ValueError(f"Missing research references: {missing}")
    db.executescript("""
        CREATE TABLE anchors AS
          WITH RECURSIVE guides(title,ref) AS (
            SELECT title,guide FROM questions
            UNION ALL SELECT g.title, s.ref FROM sections s JOIN guides g ON s.parent=g.ref
          )
          SELECT path, title, name AS basis, 100 - analogy * 20 AS weight FROM proofs
          UNION SELECT m.path, q.title, q.ref, 50 FROM guides q JOIN mentions m ON m.ref=q.ref
          UNION SELECT d.path, r.title, r.evidence, 45 FROM relations r
            JOIN declarations d ON d.name=r.subject WHERE r.relation='refutes'
          UNION SELECT m.path, r.title, r.evidence, 40 FROM relations r
            JOIN mentions m ON m.ref=r.evidence WHERE r.relation='refutes'
          UNION SELECT r.path, g.title, r.via, 35 FROM reading r
            JOIN guides g ON g.ref=r.ref WHERE r.category='guide' AND r.path!=r.via;
        CREATE TABLE choices AS
          WITH nearby AS (
            SELECT path, other, n FROM neighbors UNION ALL SELECT other, path, n FROM neighbors
          ), candidates AS (
            SELECT path, title, basis, weight, 0 AS n FROM anchors
            UNION ALL
            SELECT n.path, a.title, n.other, 10, n.n FROM nearby n JOIN anchors a ON n.other=a.path
            WHERE a.weight>=80 OR (a.weight>=40 AND n.n>1)
          )
          SELECT path, title, basis, row_number() OVER
            (PARTITION BY path ORDER BY weight DESC, n DESC, title, basis) AS priority
          FROM candidates;
        CREATE INDEX best_choice ON choices(path,priority);
        CREATE VIEW contexts AS
          SELECT m.path, c.title, c.basis, r.ref, r.via,
            coalesce(q.brief, nullif(trim(m.doc),''), m.module)
            || coalesce(char(10)||r.via||char(10)||r.ref, '') AS brief FROM modules m
            LEFT JOIN choices c ON m.path=c.path AND c.priority=1
            LEFT JOIN reading r ON m.path=r.path AND r.category='guide'
            LEFT JOIN questions q ON c.title=q.title;
    """)


def worktrees():
    """Return the paths and revisions of the registered Git worktrees."""
    heads = subprocess.check_output(["git", "worktree", "list", "--porcelain", "-z"], text=True)
    trees = {}
    for field in heads.split("\0"):
        if field.startswith("worktree "):
            root = Path(field.removeprefix("worktree "))
        elif field.startswith("HEAD "):
            trees[root] = field.removeprefix("HEAD ")
    return trees


def other_sections(db, trees, title, paths):
    """Show new sections in other worktrees without a change to the local proof index.

    Compare the committed guides at each distinct revision outside this history.
    Use a direct link to one of the files or a phrase from the question.
    """
    roots = {rev: root for root, rev in trees.items()}
    revisions = subprocess.check_output(["git", "rev-list", *roots, "--not", "HEAD"], text=True)
    for rev in sorted(roots.keys() & set(revisions.splitlines())):
        changes = subprocess.check_output(
            ["git", "diff", "--name-only", "--diff-filter=AM", "-z", f"HEAD...{rev}", "--", "*.md"],
            text=True,
        )
        with closing(sqlite3.connect(":memory:")) as notes:
            library.index_guides(
                notes,
                (
                    (Path(p), subprocess.check_output(["git", "show", f"{rev}:{p}"], text=True))
                    for p in changes.split("\0")
                    if p
                ),
            )
            for ref, heading, line in notes.execute("SELECT ref,title,line FROM sections"):
                if db.execute("SELECT 1 FROM sections WHERE ref=?", (ref,)).fetchone():
                    continue
                links = notes.execute("SELECT path FROM mentions WHERE ref=?", (ref,))
                phrases = " OR ".join(f'"{a} {b}"' for a, b in pairwise(keywords(heading)))
                if any(path in paths for (path,) in links) or (
                    title
                    and phrases
                    and db.execute(
                        "SELECT 1 FROM topics WHERE title=? AND topics MATCH ?",
                        (title, f"{{title terms}} : ({phrases})"),
                    ).fetchone()
                ):
                    print(f"Other checkout · {heading} ({roots[rev] / urldefrag(ref).url}:{line})")


def recent(db, title, paths, guide):
    """Show results in this checkout, the last fetch and other worktrees."""
    roots = worktrees()
    other = set(roots.values())
    for path in paths:
        if not Path(path).exists():
            for root in roots:
                if (root / path).is_file():
                    print(f"Another checkout contains {root / path}")
                    break
    base = "refs/remotes/origin/main"
    upstream = (
        subprocess.run(["git", "show-ref", "--verify", "--quiet", base], check=False).returncode == 0
    )
    groups = [("Recent local results", ["HEAD"])]
    if upstream:
        groups.append(("Other results at the last fetch", [f"HEAD..{base}"]))
    if other:
        exclude = ["HEAD", base] if upstream else ["HEAD"]
        groups.append(("Other worktrees, outside this history", [*other, "--not", *exclude]))
    for label, revs in groups:
        cmd = ["git", "--literal-pathspecs", "log", "-2", "--no-merges", "--format=%cs  %s", *revs, "--"]
        rows = subprocess.check_output([*cmd, *paths], text=True).strip()
        if not rows and guide and not guide.endswith(".lean"):
            path = urldefrag(guide).url
            rows = subprocess.check_output([*cmd, path], text=True).strip()
            label += f" · shared guide {path}"
        if rows:
            print(f"\n{label}\n{rows}")
    other_sections(db, roots, title, paths)


def keywords(text):
    """Return the mathematical words of a heading or a question."""
    words = re.findall(r"[^\W_]+", unicodedata.normalize("NFKC", text.casefold()))
    filler = {
        "a",
        "all",
        "an",
        "and",
        "any",
        "are",
        "at",
        "can",
        "do",
        "for",
        "from",
        "i",
        "in",
        "is",
        "of",
        "on",
        "the",
        "to",
        "with",
    }
    return [word for word in words if word not in filler]


def terms(text):
    """Use words of the question as literal search terms."""
    words = keywords(text)
    phrases = [f"{a} {b}" for a, b in pairwise(words)]
    return " OR ".join(f'"{term}"' for term in dict.fromkeys(words + phrases))


def choose(db, subject, indexed):
    """Find a question for the subject and give the source of an indirect match.

    Use the declarations in the database only with a current index. If a short name
    matches different declarations, return no question.
    """
    if not subject:
        return None, None
    name = None
    if subject.endswith(".lean"):
        path = subject
    else:
        table = "declarations" if indexed else "proofs"
        hits = db.execute(
            f"""SELECT DISTINCT name,path FROM {table}
                WHERE name=:q OR substr(name, -length(:q)-1)='.'||:q
                ORDER BY name=:q DESC LIMIT 2""",
            {"q": subject},
        ).fetchall()
        if len(hits) > 1 and (hits[0][0] != subject or hits[1][0] == subject):
            return None, None
        name, path = hits[0] if hits else (None, None)
        if not hits and ("." in subject or "_" in subject) and not any(map(str.isspace, subject)):
            return None, None
    if path:
        direct = db.execute(
            "SELECT title FROM proofs WHERE path=? AND (? IS NULL OR name=?) ORDER BY analogy,title LIMIT 1",
            (path, name, name),
        ).fetchone()
        if direct:
            return direct[0], None
        if indexed:
            return db.execute("SELECT title,basis FROM contexts WHERE path=?", (path,)).fetchone() or (
                None,
                None,
            )
        return None, None
    query = terms(subject)
    if query:
        hit = db.execute(
            """
            SELECT title FROM topics WHERE topics MATCH ?
            ORDER BY bm25(topics,10,6,4,3),title LIMIT 1
        """,
            (query,),
        ).fetchone()
        if hit:
            return hit[0], None
    return None, None


def proof(db, subject):
    """Show the statement and references of a declaration by full or short name."""
    hits = db.execute(
        """
        SELECT name, path, line, kind, statement, doc FROM declarations
        WHERE name=:q OR substr(name,-length(:q)-1)='.'||:q ORDER BY name=:q DESC,name,path
    """,
        {"q": subject},
    ).fetchall()
    if not hits:
        return False
    if len(hits) > 1 and (hits[0][0] != subject or hits[1][0] == subject):
        print("Multiple declarations")
        for name, path, line, *_ in hits:
            print(f"- {name} ({path}:{line})")
        return True
    name, path, line, kind, statement, doc = hits[0]
    print(f"{kind} {name} ({path}:{line})")
    if doc:
        print(doc)
    print(statement)
    for label, sql in (
        (
            "Uses",
            """SELECT callee, target, part FROM dependencies WHERE caller=? AND source=?
                    ORDER BY part, callee_kind!='theorem', callee""",
        ),
        (
            "Used by",
            """SELECT caller, source, part FROM dependencies WHERE callee=? AND target=?
                       ORDER BY part, caller_kind!='theorem', caller""",
        ),
    ):
        rows = db.execute(sql, (name, path)).fetchall()
        print(f"\n{label} · {len(rows)} project references")
        for other, file, part in rows[:10]:
            print(f"- {other} ({file}, {part})")
    return True


def find(db, subject):
    """Search Lean names, statements, module notes and guide sections."""
    if subject.endswith(".lean"):
        module_context(db, subject)
        return
    if proof(db, subject):
        return
    query = terms(subject)
    if query:
        rows = db.execute(
            """
            SELECT title, ref FROM library WHERE library MATCH ?
            ORDER BY bm25(library,3,6,1),ref LIMIT 12
        """,
            (query,),
        ).fetchall()
        if rows:
            for name, ref in rows:
                print(f"- {name} ({ref})")
            return
    print("No library match.")


def module_context(db, path, title=None):
    """Show related proofs and guides for a file with or without a question."""
    info = db.execute("SELECT doc FROM modules WHERE path=?", (path,)).fetchone()
    if not info:
        print(f"No declaration index for {path} in this checkout.")
        return
    if title:
        for (other,) in db.execute(
            """
            SELECT title FROM anchors WHERE path=? AND title!=? AND weight>=40
            GROUP BY title ORDER BY max(weight) DESC,title LIMIT 2
        """,
            (path, title),
        ):
            print(f"Also related · {other}")
    if not title:
        print(f"\n{path}")
        if info[0]:
            print(info[0].strip())
        for name, line in db.execute(
            """
            SELECT name,line FROM declarations WHERE path=? AND NOT internal ORDER BY line LIMIT 5
        """,
            (path,),
        ):
            print(f"- {name} (line {line})")
    for category, ref, via in db.execute(
        """
        SELECT category,ref,via FROM reading WHERE path=? ORDER BY category
    """,
        (path,),
    ):
        if not title or (category == "guide" and via != path):
            print(f"Nearby {category} · {ref}\n{via}")
    shared = db.execute(
        """
        SELECT a.name, b.name, b.path, t.name FROM declarations a
        JOIN uses u ON u.source=a.rowid JOIN declarations t ON u.target=t.rowid
        JOIN uses v ON v.target=u.target JOIN declarations b ON b.rowid=v.source
        WHERE a.path=? AND a.path!=b.path AND u.part='proof' AND v.part='proof'
          AND NOT a.internal AND NOT b.internal AND NOT t.internal AND t.kind='theorem'
        ORDER BY b.name IN (SELECT name FROM proofs WHERE title=? AND analogy) DESC,
                 (SELECT count(*) FROM uses WHERE target=t.rowid), a.name, b.name, t.name LIMIT 1
    """,
        (path, title),
    ).fetchone()
    if shared:
        a, b, file, t = shared
        print(f"\nShared proof dependency\n{a} and {b} ({file}) both use {t}.")


def guide_section(db, subject):
    """Find a heading with all the search words or a unique section with those words."""
    words = dict.fromkeys(keywords(subject))
    if len(words) < 2 or not any(word.isalpha() for word in words):
        return None
    query = " AND ".join(
        '("specified" OR "prescribed")' if word in {"specified", "prescribed"} else f'"{word}"'
        for word in words
    )
    for field in ("title", "body"):
        hits = db.execute(
            """SELECT title,ref FROM library WHERE ref LIKE '%.md#%' AND library MATCH ?
               ORDER BY title=? COLLATE NOCASE DESC, bm25(library),ref LIMIT 2""",
            (f"{field} : ({query})", subject),
        ).fetchall()
        if len(hits) == 1:
            return hits[0]
        if hits:
            exact = [hit for hit in hits if hit[0].casefold() == subject.casefold()]
            return exact[0] if len(exact) == 1 else None
    return None


def show(db, action, subject, indexed, title, basis):
    """Show a brief, mathematical graph or library match for the assignment."""
    if action == "graph":
        if subject and not title:
            print("No question matches this query.")
            return
        for src, rel, dst in db.execute(
            """
            SELECT DISTINCT subject,relation,object FROM relations
            WHERE ? IS NULL OR title=? OR object=? ORDER BY relation,subject,object
        """,
            (title, title, title),
        ):
            print(f"{src} → {rel} → {dst}")
        return
    files = [p for (p,) in db.execute("SELECT DISTINCT path FROM proofs WHERE title=?", (title,))]
    if subject.endswith(".lean") and subject not in files:
        files.append(subject)
    if action == "find":
        if title:
            print(f"Related question · {title}\n")
            for name, path in db.execute("SELECT name,path FROM proofs WHERE title=?", (title,)):
                print(f"- {name} ({path})")
            for status, claim, source in db.execute(
                """SELECT o.status,o.claim,o.witness FROM relations r JOIN obstructions o ON o.claim=r.object
                   WHERE r.title=? AND r.relation='refutes'""",
                (title,),
            ):
                print(f"- {status} · {claim} ({source})")
            print()
        find(db, subject)
        if files:
            other_sections(db, worktrees(), title, files)
        return
    if not subject:
        print("Research questions\n")
        for (key,) in db.execute("SELECT title FROM questions ORDER BY title"):
            print(f"- {key}")
        print("\nUse a question, a proof name or a source file for the assignment brief.")
        return
    if title:
        brief, guide = db.execute("SELECT brief,guide FROM questions WHERE title=?", (title,)).fetchone()
        exact = indexed and not subject.endswith(".lean") and proof(db, subject)
        if exact:
            print()
        if basis:
            print(f"Related through {basis}\n")
        print(brief)
        if not exact and not subject.endswith(".lean"):
            section = guide_section(db, subject)
            if section and section[1] not in brief:
                print(f"\nRelated section · {section[0]} ({section[1]})")
        recent(db, title, files, guide)
    else:
        print("No single question matches this assignment.")
        if subject.endswith(".lean"):
            recent(db, title, [subject], subject)
    if indexed:
        if subject.endswith(".lean"):
            module_context(db, subject, title)
        elif not title:
            find(db, subject)
        query = terms(subject)
        if not subject.endswith(".lean") and query and not title:
            matches = db.execute(
                """
                SELECT ref FROM library WHERE ref LIKE 'ProofAttempts.md#%' AND library MATCH ?
                ORDER BY bm25(library),ref LIMIT 2
            """,
                ("title: (" + query + ")",),
            ).fetchall()
            for (ref,) in matches:
                print(f"Related attempt · {ref}")
    else:
        print("\nSource records only. Run `uv run research/brief.py index` for Lean references.")


def main():
    """Use the assignment or the changed proof files."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "words", nargs="*", help="file, proof or question. Use index, find QUERY or graph [QUESTION]."
    )
    args = parser.parse_args().words
    root = Path(__file__).resolve().parent.parent
    action = args.pop(0) if args and args[0] in {"index", "find", "graph"} else "brief"
    subject = " ".join(args).strip()
    if (action == "find" and not subject) or (action == "index" and subject):
        parser.error("Use index without arguments or find with a search term.")
    file = Path(subject).resolve() if subject.endswith(".lean") else None
    os.chdir(root)
    if file:
        checkout = root
        if not file.is_relative_to(root):
            checkout = next((p for p in worktrees() if file.is_relative_to(p)), None)
            if not checkout:
                parser.error("Use a Lean file in a worktree of this repository.")
            print(
                f"The file is in a different checkout. The brief uses the sources in {root}.",
                file=sys.stderr,
            )
        subject = str(file.relative_to(checkout))
    subjects = [subject]
    if not subject and action == "brief":
        changed = subprocess.check_output(
            ["git", "diff", "HEAD", "--name-only", "-z", "--", "*.lean"], text=True
        )
        new = subprocess.check_output(
            ["git", "ls-files", "--others", "--exclude-standard", "-z", "--", "*.lean"], text=True
        )
        subjects = [p for p in (changed + new).split("\0") if p and p != str(library.EXTRACT)] or [""]
    modules, guides, digest = library.sources()
    paths = {m: m.replace(".", "/") + ".lean" for m in modules}
    subjects = [paths.get(item, item) for item in subjects]
    db = None
    notes_changed = False
    if library.INDEX.is_file():
        db = sqlite3.connect(library.INDEX.resolve().as_uri() + "?mode=ro", uri=True)
        saved = db.execute("SELECT lean,digest FROM snapshot").fetchone()
        if saved != digest:
            notes_changed = saved[0] == digest[0]
            db.close()
            db = None
            print("The sources changed. The previous index does not apply.", file=sys.stderr)
    if db is None:
        db = sqlite3.connect(":memory:")
        library.index_guides(db, ((p, p.read_text()) for p in guides))
        add_records(db)
        indexed = False
    else:
        indexed = True
    if not indexed and (
        notes_changed
        or action in {"index", "find"}
        or any(item in paths.values() and not choose(db, item, False)[0] for item in subjects)
    ):
        print("Index the checkout.", file=sys.stderr)
        library.build(modules, guides, digest, add_contexts)
        db.close()
        db = sqlite3.connect(library.INDEX.resolve().as_uri() + "?mode=ro", uri=True)
        indexed = True
    if action == "index":
        for table in ["modules", "declarations", "uses", "sections", "questions", "obstructions"]:
            print(table, db.execute(f"SELECT count(*) FROM {table}").fetchone()[0])
    else:
        shown = set()
        for item in subjects:
            title, basis = choose(db, item, indexed)
            if title is None or title not in shown:
                show(db, action, item, indexed, title, basis)
                shown.add(title)
    db.close()


if __name__ == "__main__":
    main()
