"""Render a self-contained guide next to the downloaded, unmodified proof files."""

import base64
from html import escape as esc
from pathlib import Path

from . import ROOT

STYLE = """
*{box-sizing:border-box}body{margin:0;background:#faf9f5;color:#192f38;font:17px/1.55 system-ui}
main{max-width:960px;margin:0 auto;padding:3em 5%}h1,h2{font:normal clamp(1.65rem,4vw,2.2rem)/1.18 Georgia,serif}
h1{font-size:clamp(2.35rem,6vw,3.5rem);margin:.28em 0}header{margin-bottom:2em}
a{color:#00695d;text-underline-offset:3px}a:hover{color:#a14024}summary{cursor:pointer;font-weight:600}
article{border-top:2px solid #1c423f;padding:2em 0;scroll-margin-top:1em}
h2{margin:.45em 0}small,footer{color:#4a5962}code{overflow-wrap:anywhere}
aside{background:#efede2;padding:.9em 1.1em;border-left:4px solid #b26839;margin:1em 0}
details{border-top:1px solid #c4cec9;padding:.85em 0}li{padding:.3em 0;overflow-wrap:anywhere}
.eyebrow{font-weight:650;letter-spacing:.12em;font-size:.77rem;color:#91502c;text-transform:uppercase}
.brand{display:flex;align-items:center;gap:8px;font:30px/1 Georgia,serif;letter-spacing:-.04em}
.brand img{border-radius:50%;margin-left:-8px}
@media(max-width:575px){.brand{font-size:22px;gap:5px}.brand img{width:62px;height:62px;margin-left:-5px}}
header .eyebrow{margin-top:1.5em}
nav{display:flex;flex-wrap:wrap;gap:.5em 1em;margin:1.4em 0}nav a{font-size:1rem}
li::marker{color:#975034}strong{font-weight:620}footer{border-top:1px solid #bac3bb;padding:1.5em 0}
@media print{details>*{display:block}article{break-before:page}}
"""


def render(collection, references, graphs, prefix=""):
    def link(key, label, page=None):
        url = prefix + key + (f"#page={page}" if page else "")
        return f'<a href="{esc(url)}">{esc(str(label))}</a>'

    rows = collection["records"]
    title = "Mathematical proofs with Cogentic"
    icon = base64.b64encode((ROOT / "docs/favicon.svg").read_bytes()).decode("ascii")
    logo = base64.b64encode((ROOT / "docs/mark.png").read_bytes()).decode("ascii")
    out = [
        '<!doctype html><html lang="en"><meta charset="utf-8">',
        '<meta name="viewport" content="width=device-width,initial-scale=1">',
        f'<link rel="icon" href="data:image/svg+xml;base64,{icon}">',
        f'<title>Atemporal Math · {title}</title><style>{STYLE}</style><main id="top"><header>',
        f'<div class="brand"><img width="88" height="88" alt="" src="data:image/png;base64,{logo}">'
        "Atemporal Math</div>",
        f'<div class="eyebrow">Cogentic collection · {esc(collection["snapshot"])}</div>',
        f"<h1>{title}</h1>",
        f"<p>{len(rows)} manuscripts · {sum(r['pages'] for r in rows.values())} pages · {len(graphs)} Lean projects</p>",
        "<p>Follow a mathematical step to the page that uses it. The numbered links open the original PDFs. "
        "The formal projects were indexed from source without running Lean.</p>",
        "<nav>",
    ]
    for key in rows:
        out.append(f'<a href="#{esc(key)}">{esc(key.replace("-", " "))}</a>')
    out.append(
        "</nav>"
        + link(collection["methods"]["pdf"], "Read the Cogentic methods paper")
        + "</header>"
    )
    for i, (key, r) in enumerate(rows.items(), 1):
        pdf = r["pdf"]
        out.extend(
            [
                f'<article id="{key}"><div class="eyebrow">{i:02d} / {len(rows):02d} · {r["pages"]} pages</div>',
                f"<h2>{esc(r['title'])}</h2><small>{esc(', '.join(r['authors']))}</small>",
                f"<p>{esc(r['result'])}</p><p>{esc(r['limits'])}</p>",
            ]
        )
        if key == "sample-compression":
            links = [
                link(pdf, "arXiv edition"),
                link(r["alternate"], "Google edition"),
                link(r["attribution"], "Google edition attribution and terms"),
            ]
            out.append(f"<p>Page links refer to the arXiv edition. {esc(r['license'])}</p>")
        else:
            links = [link(pdf, "Open full proof"), link(r["attribution"], "Attribution and terms")]
        out.append("<p>" + " · ".join(links) + "</p>")
        if r.get("review"):
            out.append("<aside><strong>Review note</strong> " + esc(r["review"]) + "</aside>")
        status = r["formal"]["status"]
        if status == "announced":
            out.append(
                f"<p>Google reports a Lean {esc(r['formal']['lean'])} formalization. Its companion source was absent from this snapshot.</p>"
            )
        elif status == "paper":
            out.append("<p>Paper only. No formal project was identified in the release.</p>")
        out.append("<details open><summary>Selected proof dependencies</summary><ol>")
        for e in r["outline"]:
            out.append(
                f"<li><strong>{esc(e['from'])}</strong> uses {esc(e['uses'])}. "
                + esc(e["why"])
                + " "
                + link(pdf, f"Page {e['page']}", e["page"])
                + "</li>"
            )
        out.append("</ol></details>")
        idx = references[key]
        out.append(
            "<details><summary>Printed labels and references</summary><p>These are page matches. A mention alone cannot establish a dependency.</p><ul>"
        )

        def pages(nums, source=pdf):
            return ", ".join(link(source, n, n) for n in nums)

        for label, hits in idx["labels"].items():
            out.append(f"<li>{esc(label)} · {pages(hits)}</li>")
        out.append("</ul><strong>Bibliography</strong><ul>")
        for num, page in idx["bibliography"].items():
            hits = idx["citations"].get(num, [])
            out.append(
                "<li>"
                + link(pdf, "[" + num + "]", page)
                + (" · cited on " + pages(hits) if hits else "")
                + "</li>"
            )
        out.append("</ul></details>")
        if key in graphs:
            g = graphs[key]
            project = r["formal"]["project"]
            src = project if project.endswith(".gz") else project + "/ErdosHajnal/Proof.lean"
            out.append(
                f"<details><summary>Lean sources and dependencies</summary><p>{esc(g['lean_toolchain'])} · "
                f"{g['counts']['modules']:,} modules · {g['counts']['internal_imports']:,} internal imports</p>"
            )
            out.append(
                link(
                    src, "Open source archive" if src.endswith(".gz") else "Open proof entry point"
                )
                + "<ul>"
            )
            for t in g["targets"]:
                if t["role"] == "challenge":
                    continue
                loc = g["modules"][t["module"]]["path"]
                out.append(
                    f"<li><code>{esc(t['name'])}</code> · {esc(loc)} line {t['line']} · {t['reachable_modules']:,} reachable modules</li>"
                )
            out.append("</ul>Library archives<ul>")
            for lib in r["formal"]["libraries"]:
                out.append("<li>" + link(lib, Path(lib).name) + "</li>")
            out.append("</ul></details>")
        out.append('<a href="#top">Back to contents</a></article>')
    out.append(
        "<footer>Bibliographic entries only · "
        + esc(" · ".join(collection["bibliography_only"]))
        + "</footer></main></html>"
    )
    return "\n".join(out) + "\n"
