"""Fill in the missing vertical metrics of TeX symbol fonts for PDF readers."""
from pathlib import Path
import sys

import pymupdf


def fill_metrics(path):
    # xdvipdfmx can emit a zero height and depth for AMS and Latin Modern
    # symbols. Use the vertical metrics of the companion Latin Modern font.
    # The bounding box includes extensible delimiters and is not a line height.
    with pymupdf.open(path) as doc:
        descriptors = [i for i in range(1, doc.xref_length())
                       if doc.xref_get_key(i, "Type") == ("name", "/FontDescriptor")]
        keys = ("Ascent", "Descent")

        def metrics(i):
            return tuple(doc.xref_get_key(i, k)[1] for k in keys)

        def name(i):
            return doc.xref_get_key(i, "FontName")[1].split("+")[-1]

        missing = [i for i in descriptors if metrics(i) == ("0", "0") and
                   name(i).startswith(("MSAM", "MSBM", "LMMathSymbols", "LMMathExtension"))]
        if not missing:
            return
        reference = next(metrics(i) for i in descriptors if name(i) == "LMRoman10-Regular")
        assert float(reference[0]) > 0 > float(reference[1])
        for i in missing:
            for key, value in zip(keys, reference):
                doc.xref_set_key(i, key, value)
        # No changes to the glyphs, drawing commands or links.
        tmp = path.with_suffix(".metrics.pdf")
        doc.save(tmp, garbage=3, deflate=True, use_objstms=1, no_new_id=True)
    tmp.replace(path)


if __name__ == "__main__":
    for filename in sys.argv[1:]:
        fill_metrics(Path(filename))
