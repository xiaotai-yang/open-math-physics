"""Compile the manuscripts and assemble a bookmarked reading copy with local links.

Run from this directory using python assemble.py. Use --compiled for existing
chapter PDFs, with a guide from tmp/pdfs/guide.pdf. Requires pdfLaTeX and pypdf.
"""
from pathlib import Path
from contextlib import nullcontext
from tempfile import TemporaryDirectory
import sys
import shutil
import subprocess
import zipfile
from pypdf import PdfReader, PdfWriter
from pypdf.constants import PageLabelStyle
from pypdf.generic import (NameObject, ArrayObject, DictionaryObject, TextStringObject,
                           FloatObject, NullObject)

CHAPTERS=[
    ("guide","Reading guide"),
    ("gaussian","Three decay laws in link models"),
    ("bound","Undistillable thermal entanglement"),
    ("arrays","Anticommuting endpoint tests"),
    ("packets","Distillation at growing multiples of the thermal length"),
    ("registers","A register estimate for thermal quantum leads"),
    ("collars","Formation by simultaneous local measurements"),
    ("intervals","Negativity on unions of intervals"),
    ("islands","Negativity for many observed regions"),
    ("onecut","A trace approximation for the partial transpose"),
    ("stabilizers","A stabilizer obstruction"),
    ("branches","Formation from local amplitude corrections"),
    ("transfer","A two-step matrix estimate"),
    ("localization","Formation from two copies"),
    ("registration","Classical agreement and quantum coherence"),
    ("ppt-rate","The PPT rate of thermal Majorana pairs"),
    ("profile","Formation for Majorana correlations"),
    ("rare","Ordinary distillation at arbitrary distance with a single receiving spin"),
    ("length","Exact entanglement length on chains and strips"),
    ("commutator","Logarithmic negativity from a commutator at one boundary"),
    ("contours","Independent imaginary positions for separated systems"),
    ("orbits","Rotation of local boundary interactions"),
    ("manycuts","A simultaneous area estimate for many thermal insertions"),
    ("filters","Distant filters and a sharp volume threshold"),
    ("branches-rate","The probability of obtaining a Bell pair by local filters"),
    ("several-small","A superexponential tail for many small regions"),
    ("communication","Classical communication and the asymptotic distillation rate"),
]
PDF=Path("output/pdf")
OUT=PDF/"thermal-entanglement.pdf"

def compile_all(tmp):
    PDF.mkdir(parents=True,exist_ok=True)
    for short,_ in CHAPTERS:
        print("Compiling",short,flush=True)
        for _ in range(3):
            proc=subprocess.run(["pdflatex","-interaction=nonstopmode","-halt-on-error",
                                 "-output-directory="+str(tmp),f"tex/{short}.tex"],
                                capture_output=True,text=True)
            if proc.returncode:
                raise RuntimeError(proc.stdout[-2500:])
        if any(w in proc.stdout for w in ["Overfull", "undefined references", "multiply defined"]):
            raise RuntimeError(f"Check layout or cross references in {short}")
        if short!="guide":
            shutil.copyfile(tmp/f"{short}.pdf",PDF/f"{short}.pdf")

def append_tree(writer,doc,items,base,parent):
    last=parent
    for item in items:
        if isinstance(item,list):
            append_tree(writer,doc,item,base,last)
        else:
            here=doc.get_destination_page_number(item)
            if here is None or here<0:
                continue
            last=writer.add_outline_item(item.title,base+here,parent=parent,is_open=False)

def action(target,top=None):
    if top is None:
        dest=ArrayObject([target.indirect_reference,NameObject("/Fit")])
    else:
        dest=ArrayObject([target.indirect_reference,NameObject("/XYZ"),
                          NullObject(),FloatObject(float(top)),NullObject()])
    return DictionaryObject({NameObject("/Type"): NameObject("/Action"),
                             NameObject("/S"): NameObject("/GoTo"),
                             NameObject("/D"): dest})

def letter_prefix(i):
    label=""
    while i:
        i,digit=divmod(i-1,26)
        label=chr(65+digit)+label
    return label

def merge(tmp):
    readers={key:PdfReader((tmp if key=="guide" else PDF)/(key+".pdf")) for key,_ in CHAPTERS}
    writer=PdfWriter()
    starts={}
    for short,_ in CHAPTERS:
        starts[short]=len(writer.pages)
        for p in readers[short].pages:
            writer.add_page(p)
    linked=set()
    for i,(short,title) in enumerate(CHAPTERS):
        r=readers[short]
        base=starts[short]
        pref=letter_prefix(i)
        writer.set_page_label(base,base+len(r.pages)-1,style=PageLabelStyle.DECIMAL,
                              prefix=pref,start=1)
        root=writer.add_outline_item((pref+"  " if pref else "")+title,base,
                                     bold=True,is_open=(not i))
        append_tree(writer,r,r.outline,base,root)
        names=r.named_destinations
        for num in range(len(r.pages)):
            page=writer.pages[base+num]
            for aref in page.get("/Annots",[]):
                a=aref.get_object()
                src=a.get("/A")
                if not src: continue
                src=src.get_object()
                if src.get("/S")=="/URI":
                    uri=str(src["/URI"])
                    if uri.startswith("part:"):
                        key=uri.split(":",1)[1]
                        linked.add(key)
                        a[NameObject("/A")]=action(writer.pages[starts[key]])
                    elif not uri.startswith("https://"):
                        raise ValueError("Unexpected external link "+uri)
                elif src.get("/S")=="/GoTo":
                    name=src["/D"]
                    if isinstance(name,ArrayObject):
                        continue
                    pt=names[str(name)]
                    index=r.get_destination_page_number(pt)
                    assert 0<=index<len(r.pages)
                    y=pt.top
                    a[NameObject("/A")]=action(writer.pages[base+index],
                                                 None if isinstance(y,NullObject) else y)
                else:
                    raise ValueError(src)
    assert set(readers)-{"guide"}<=linked
    writer.add_metadata({"/Title":"Entanglement across a thermal buffer",
         "/Subject":"Formation, logarithmic negativity and distillation in spin Gibbs states"})
    writer.page_mode="/UseOutlines"
    writer.write(OUT)
    final=PdfReader(OUT)
    count=0; ext=0
    page_ids={p.indirect_reference.idnum for p in final.pages}
    for p in final.pages:
        for x in p.get("/Annots",[]):
            d=x.get_object().get("/A")
            if not d: continue
            d=d.get_object()
            if d.get("/S")=="/GoTo":
                assert d["/D"][0].idnum in page_ids
                count+=1
            if d.get("/S")=="/URI":
                assert str(d["/URI"]).startswith("https://")
                ext+=1
    print(len(final.pages),"pages,",count,"internal and",ext,"external links")
    print("Sections",[(k,b+1,final.page_labels[b]) for k,b in starts.items()])

def archive():
    src=Path("output/thermal-entanglement-source.zip")
    items=[Path("assemble.py"),Path("README.md")]
    items+=sorted(Path("tex").glob("*.tex"))
    for suffix in ("py","txt"):
        items+=sorted(Path("checks").glob("*."+suffix))
    with zipfile.ZipFile(src,"w",compression=zipfile.ZIP_DEFLATED) as z:
        for item in items:
            if item.is_file(): z.write(item)
    with zipfile.ZipFile(src) as z:
        assert z.testzip() is None
        print(src, len(z.namelist()),"files")

if __name__=="__main__":
    done="--compiled" in sys.argv
    with (nullcontext("tmp/pdfs") if done else TemporaryDirectory(prefix="thermal-notes-")) as path:
        tmp=Path(path)
        if not done: compile_all(tmp)
        merge(tmp)
        archive()
