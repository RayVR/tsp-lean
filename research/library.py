"""Build a local index from Lean and the proof guides."""

import hashlib
import json
import sqlite3
import subprocess
import tempfile
import tomllib
from pathlib import Path
from urllib.parse import unquote, urlsplit

import networkx as nx
from markdown_it import MarkdownIt
from mdit_py_plugins.anchors import anchors_plugin

INDEX = Path(".lake/research.sqlite")
EXTRACT = Path("research/Extract.lean")
RECORDS = Path("research/questions.toml")
LITERATURE = Path("research/Literature.md")


def sources():
    """Return the Lake modules, guides and input digests for Lean and the full index."""
    with Path("lakefile.toml").open("rb") as file:
        modules = [m for lib in tomllib.load(file)["lean_lib"] for m in lib["roots"]]
    topics = [p.parent for p in Path().glob("*/README.md")]
    guides = sorted([*Path().glob("*.md"), *(p for topic in topics for p in topic.glob("*.md"))])
    paths = [Path(module.replace(".", "/") + ".lean") for module in modules]
    digest = hashlib.sha256()
    paths += [
        Path("lakefile.toml"),
        Path("lake-manifest.json"),
        Path("lean-toolchain"),
        EXTRACT,
        Path("research/library.py"),
    ]
    stamps = []
    for files in [paths, guides + [RECORDS, Path("research/brief.py")]]:
        for path in files:
            digest.update(str(path).encode() + b"\0")
            digest.update(hashlib.sha256(path.read_bytes()).digest())
        stamps.append(digest.hexdigest())
    return modules, guides, tuple(stamps)


def extract(db, modules, folder):
    """Read the constants with a source location in each Lake module."""
    # Three programs declare `main`. Import two of them in different Lean environments.
    programs = ["experiments.First", "benchmarks.Replay"]
    groups = [[m for m in modules if m not in programs], *[[m] for m in programs if m in modules]]
    for group in groups:
        file = folder / "Entries.lean"
        file.write_text("".join(f"import {m}\n" for m in group) + EXTRACT.read_text())
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", file], check=True)
        with file.with_suffix(".jsonl").open() as stream:
            for line in stream:
                row = json.loads(line)
                if "module" in row:
                    module = row["module"]
                    path = module.replace(".", "/") + ".lean"
                    db.execute(
                        "INSERT INTO modules VALUES (?,?,?)", (path, module, "\n".join(row["docs"]))
                    )
                    db.executemany(
                        "INSERT INTO imports VALUES (?,?)",
                        ((path, m.replace(".", "/") + ".lean") for m in row["imports"]),
                    )
                else:
                    db.execute(
                        "INSERT INTO declarations VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",
                        (
                            path,
                            row["name"],
                            row["kind"],
                            row["line"],
                            row["col"],
                            row["privateName"],
                            row["internal"],
                            row["doc"].strip(),
                            row["statement"],
                            json.dumps(row["binders"], ensure_ascii=False),
                            row["conclusion"],
                            json.dumps(row["typeRefs"]),
                            json.dumps(row["valueRefs"]),
                        ),
                    )
    found = {m for (m,) in db.execute("SELECT module FROM modules")}
    if found != set(modules):
        raise ValueError(f"Lean and Lake disagree on modules {found ^ set(modules)}")


def index_guides(db, guides):
    """Read headings, section bounds and source links from pairs of paths and Markdown text."""
    db.executescript("""
        CREATE TABLE sections(ref TEXT PRIMARY KEY, title TEXT, line INTEGER, content TEXT, parent TEXT);
        CREATE TABLE mentions(ref TEXT, path TEXT, PRIMARY KEY(ref, path));
        CREATE INDEX by_mention ON mentions(path);
    """)
    parser = MarkdownIt().enable("table").use(anchors_plugin, max_level=6)
    for path, source in guides:
        lines = source.splitlines()
        tokens = parser.parse(source)
        headings = [i for i, token in enumerate(tokens) if token.type == "heading_open"]
        parents = {}
        for start, end in zip(headings, headings[1:] + [len(tokens)]):
            title = "".join(node.content for node in tokens[start + 1].children)
            ref = f"{path}#{tokens[start].attrGet('id')}"
            first = tokens[start].map[0]
            stop = tokens[end].map[0] if end < len(tokens) else len(lines)
            depth = int(tokens[start].tag[1:])
            parents = {k: v for k, v in parents.items() if k < depth}
            db.execute(
                "INSERT INTO sections VALUES (?,?,?,?,?)",
                (
                    ref,
                    title,
                    first + 1,
                    "\n".join(lines[first:stop]),
                    parents.get(max(parents, default=0)),
                ),
            )
            parents[depth] = ref
            for token in tokens[start:end]:
                for node in token.children or ():
                    if node.type != "link_open":
                        continue
                    link = urlsplit(node.attrGet("href"))
                    if link.scheme or link.netloc or not link.path.endswith(".lean"):
                        continue
                    file = (path.parent / unquote(link.path)).resolve()
                    if file.is_relative_to(Path.cwd()):
                        db.execute(
                            "INSERT OR IGNORE INTO mentions VALUES (?,?)",
                            (ref, str(file.relative_to(Path.cwd()))),
                        )
    db.executescript("""
        CREATE VIRTUAL TABLE library USING fts5(ref, title, body, tokenize='porter unicode61');
        INSERT INTO library SELECT ref, title, content FROM sections;
    """)


def index_library(db, modules, guides, folder, lean_digest):
    """Use the Lean data again if only the mathematical notes or the search code changed."""
    db.executescript("""
        CREATE TABLE modules(path TEXT PRIMARY KEY, module TEXT UNIQUE, doc TEXT);
        CREATE TABLE imports(path TEXT, dependency TEXT);
        CREATE TABLE declarations(path TEXT, name TEXT, kind TEXT, line INTEGER, col INTEGER,
            private INTEGER, internal INTEGER, doc TEXT, statement TEXT, binders TEXT,
            conclusion TEXT, type_refs TEXT, value_refs TEXT, UNIQUE(name,path));
        CREATE INDEX by_module ON declarations(path);
    """)
    reuse = False
    if INDEX.is_file():
        db.execute("ATTACH DATABASE ? AS old", (INDEX.resolve().as_uri() + "?mode=ro",))
        reuse = db.execute("SELECT lean FROM old.snapshot").fetchone() == (lean_digest,)
    if reuse:
        db.executescript("""
            INSERT INTO modules SELECT * FROM old.modules;
            INSERT INTO imports SELECT * FROM old.imports;
            INSERT INTO declarations SELECT * FROM old.declarations;
        """)
    else:
        subprocess.run(["lake", "--quiet", "build"], check=True)
        extract(db, modules, folder)
    index_guides(db, ((path, path.read_text()) for path in guides))
    db.executescript("""
        CREATE TABLE uses(source INTEGER, target INTEGER, part TEXT);
        INSERT INTO uses
          SELECT d.rowid, t.rowid, 'type'
          FROM declarations d CROSS JOIN json_each(d.type_refs) ref
          JOIN declarations t ON t.name=ref.value AND (t.name!='main' OR d.path=t.path)
          UNION ALL
          SELECT d.rowid, t.rowid, CASE d.kind WHEN 'theorem' THEN 'proof' ELSE 'value' END
          FROM declarations d CROSS JOIN json_each(d.value_refs) ref
          JOIN declarations t ON t.name=ref.value AND (t.name!='main' OR d.path=t.path);
        CREATE INDEX by_source ON uses(source);
        CREATE INDEX by_target ON uses(target);
        CREATE VIEW dependencies AS
          SELECT d.name AS caller, d.path AS source, u.part, t.name AS callee, t.path AS target,
                 d.kind AS caller_kind, t.kind AS callee_kind
          FROM uses u JOIN declarations d ON d.rowid=u.source JOIN declarations t ON t.rowid=u.target;
        CREATE TABLE neighbors AS
          SELECT source AS path, target AS other, count(*) AS n FROM dependencies
            WHERE source<>target AND part!='type' GROUP BY source,target;
        CREATE INDEX by_neighbor ON neighbors(other);
        CREATE INDEX by_caller ON neighbors(path);
        INSERT INTO library SELECT path, module, doc FROM modules;
        INSERT INTO library SELECT path||':'||line, name, doc||char(10)||statement FROM declarations;
    """)
    reading_paths(db)


def reading_paths(db):
    """Find a documented application of each file, then try the other direction.

    The database supplies references from each caller to its dependencies.
    Start at the files in the guides. Save each path from the assignment to the guide.
    """
    graph = nx.DiGraph()
    graph.add_nodes_from(path for (path,) in db.execute("SELECT path FROM modules"))
    # The subject index imports all modules. It gives no information about related proofs.
    graph.add_edges_from(
        db.execute("""
        SELECT i.path, i.dependency FROM imports i JOIN modules m ON i.dependency=m.path
        WHERE i.path != 'TspLean.lean' ORDER BY i.path, i.dependency
    """),
        weight=2,
    )
    graph.add_edges_from(db.execute("SELECT path,other FROM neighbors ORDER BY path,other"), weight=1)
    db.execute(
        "CREATE TABLE reading(path TEXT, category TEXT, ref TEXT, via TEXT, PRIMARY KEY(path,category))"
    )
    for category, pattern, cutoff in [("guide", "%", None), ("obstruction", "ProofAttempts.md#%", 1)]:
        links = {}
        for path, ref in db.execute(
            """
            SELECT path,ref FROM mentions JOIN modules USING(path) WHERE ref LIKE ?
            ORDER BY ref LIKE 'research/%', ref LIKE 'README.md#%' OR ref LIKE 'Results.md#%',
                     count(*) OVER (PARTITION BY ref), ref, path
        """,
            (pattern,),
        ):
            links.setdefault(path, ref)
        if links:
            _, routes = nx.multi_source_dijkstra(
                graph.to_undirected(as_view=True), list(links), cutoff=cutoff
            )
            if category == "guide":
                _, applications = nx.multi_source_dijkstra(graph, list(links))
                routes.update(applications)
            db.executemany(
                "INSERT INTO reading VALUES (?,?,?,?)",
                (
                    (path, category, links[route[0]], " → ".join(reversed(route)))
                    for path, route in routes.items()
                ),
            )


def build(modules, guides, digest, add_topics):
    """Replace the local index after a full build with no source changes.

    Use the modules, guides and digests from sources(). The function add_topics adds the
    mathematical records. A Lean error or a change to the inputs stops the replacement.
    """
    INDEX.parent.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=INDEX.parent) as folder:
        path = Path(folder) / INDEX.name
        db = sqlite3.connect(path, uri=True)
        try:
            index_library(db, modules, guides, Path(folder), digest[0])
            add_topics(db)
            if sources()[2] != digest:
                raise RuntimeError("The sources changed during the build. Run the index command again.")
            db.execute("CREATE TABLE snapshot(lean TEXT, digest TEXT, revision TEXT)")
            revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
            db.execute("INSERT INTO snapshot VALUES (?,?,?)", (*digest, revision))
            db.commit()
        finally:
            db.close()
        path.replace(INDEX)
