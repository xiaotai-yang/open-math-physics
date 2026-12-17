"""Check the published tables against the 48 numbered CheckTables.lean entries."""
from collections import Counter
from pathlib import Path
import re
from unicodedata import normalize

import openpyxl
import pymupdf

from verify import expected, mark

ROOT = Path(__file__).resolve().parent.parent
ID = [(t, r, c) for t, rows, cols in [(1, 12, 3), (2, 6, 2)]
      for r in range(1, rows + 1) for c in range(1, cols + 1)]
KEYS = [".".join(map(str, cell)) for cell in ID]
NAMES = sum(expected, [])
LABEL = {"✓": "Proved", "×": "Refuted"}
STATUS = [LABEL.get(mark(n, i), mark(n, i)) for i, n in enumerate(NAMES)]


def check_sources():
    md = (ROOT / "README.md").read_text()
    labels = re.findall(r"✓ Lean|✗ Lean|Open [12]", "\n".join(
        line for line in md.splitlines() if re.match(r"^\| \d+ \|", line)))
    assert [{"✓ Lean": "Proved", "✗ Lean": "Refuted"}.get(x, x) for x in labels] == STATUS

    # Check the correspondence with the numbered examples. Lean checks proofs separately.
    lean = (ROOT / "lean/CheckTables.lean").read_text()
    blocks = re.split(r"^-- (\d+\.\d+\.\d+)  ", lean, flags=re.M)
    assert blocks[1::2] == KEYS
    for key, text, label in zip(KEYS, blocks[2::2], STATUS):
        header, body = text.split("\n", 1)
        assert (" Open " in header) == label.startswith("Open"), key
        assert len(re.findall("^example ", body, re.M)) == int("Open" not in label), key
        assert ("∃ F : Family" in body.split(":=")[0]) == (label == "Refuted"), key
    print("Markdown and Lean statement forms agree on all 48 cells.")


def check_pdfs():
    for name in ("gibbs-two-tables", "gibbs-two-tables-proofs", "gibbs-verification-status"):
        report = name.endswith("status")
        with pymupdf.open(ROOT / (name + ".pdf")) as doc:
            p = doc[0]
            text = p.get_textpage()
            links = p.get_links()
            if report:
                assert len(doc) == 2 and "Verified.open_three" in doc[1].get_text()
                assert "45 of 48 cells verified" in normalize("NFKC", p.get_text())
                # Drop the legend and the footer link.
                cells = [x for x in links if x.get("nameddest") in
                         {"slab", "questions", "verified"}][-48:]
            else:
                first = next(i for i, x in enumerate(links) if x.get("nameddest") == "loop")
                cells = links[first:first + 48]
                assert "Verified.open_three" in doc[5].get_text()
            assert len(cells) == 48
            for i, (key, link, label, dest) in enumerate(zip(KEYS, cells, STATUS, NAMES)):
                if report:
                    target = ("slab" if dest == "slabmodel" else
                              "questions" if label.startswith("Open") else "verified")
                    assert link["page"] == 1
                else:
                    target, label = dest, mark(dest, i)
                    if dest == "slabmodel":
                        assert link["page"] == 5
                assert link["nameddest"] == target, key
                box = link["from"] + (-2, -2, 2, 2)
                assert p.get_textbox(box, textpage=text).strip() == label, (key, box)
            assert not pymupdf.TOOLS.mupdf_warnings()
            print(name, "passed all 48 mark and destination checks.")


def check_workbook():
    file = ROOT / "gibbs-verification-status.xlsx"
    wb = openpyxl.load_workbook(file, data_only=True)
    formulas = openpyxl.load_workbook(file)["Status"]
    summary, evidence = wb["Status"], wb["Evidence"]
    assert evidence.auto_filter.ref == "A5:K53"
    assert Counter(STATUS) == {"Proved": 31, "Refuted": 14, "Open 1": 2, "Open 2": 1}
    assert " ".join(summary["A3"].value.split()) == "31 proved / 14 refuted / 3 open"
    assert formulas["A3"].value.count("COUNTIF(Evidence!F6:F53,") == 3
    for i, ((t, r, c), key, label) in enumerate(zip(ID, KEYS, STATUS), 6):
        row = (5 if t == 1 else 19) + r
        assert summary.cell(row, c + 2).value == label, key
        assert formulas.cell(row, c + 2).value == (
            f'=INDEX(Evidence!$F$6:$F$53,MATCH("{key}",Evidence!$K$6:$K$53,0))'), key
        assert evidence[f"K{i}"].value == key and evidence[f"F{i}"].value == label, key
        if c == 1:
            assert summary[f"A{row}"].hyperlink.location == f"Evidence!A{i}", key
        if key in {"1.11.2", "1.11.3"}:
            assert evidence[f"E{i}"].value == "Fails"
            assert "Verified.open_three" in evidence[f"H{i}"].value
    print("All 48 spreadsheet formulas, cached results, evidence rows and row links agree.")


if __name__ == "__main__":
    check_sources()
    check_pdfs()
    check_workbook()
