"""Assemble the noncommuting research volume after building the chapters.

Run with pypdf 6 and reportlab 4. Uses the PDF Times family and the bundled Vera fonts.
GoTo references in different studies are resolved against their own
source files, so identical LaTeX labels do not collide.
"""
from pathlib import Path
from io import BytesIO
from math import log, exp
from pypdf import PdfReader, PdfWriter
from pypdf.generic import Fit, NameObject
from pypdf.annotations import Link
import reportlab
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
fontroot=Path(reportlab.__file__).resolve().parent/"fonts"
pdfmetrics.registerFont(TTFont("Vera",str(fontroot/"Vera.ttf")))
pdfmetrics.registerFont(TTFont("VeraB",str(fontroot/"VeraBd.ttf")))
from reportlab.lib.colors import HexColor

base=Path(__file__).resolve().parent
outdir=base/"pdf"
outdir.mkdir(exist_ok=True)
outfile=outdir/"ckg-gap-and-entropy.pdf"

chapters=[
    ("Reader's guide",[
        ("reader","The question, the experiment and the remaining step")]),
    ("I     Mixing on the original samples",[
        ("mixing","From trace mixing to entropy decay"),
        ("quadratic-test","The logarithmic comparison and the Euclidean perturbation bound"),
        ("order-mixing","Order mixing, a conjugate copy and the spectral count")]),
    ("II    Testing small probabilities",[
        ("one-time","A binary experiment at a single time"),
        ("effects","The bounded-effect test and accretive truncation"),
        ("rare-tests","Localization on rare subspaces, with an extension to memories"),
        ("uniform-test","The equivalence at constant and relaxed rates")]),
    ("III   A spectral obstruction",[
        ("narrow-bands","Entropy in a narrow spectral interval"),
        ("dual-state","A second state with the same gain map"),
        ("cooling","Local transitions to lower energies"),
        ("joint-witness","Simultaneous rarity and weak downward transitions")]),
    ("IV   Comparing samples",[
        ("quantum-encoding","Removing local conservation laws"),
        ("patches","Restrictions, recurrence and the size of a completion"),
        ("two-gaps","Local comparison when both samples have gaps"),
        ("patch-entropy","Relative entropy and local discrepancies"),
        ("transverse-network","A transverse-field separation outside fixed-dimensional lattices")]),
    ("V    Changing size along gapped paths",[
        ("size-flow","Compressing a sample while retaining the gap"),
        ("vacuum-density","Counting excitations using a global gap"),
        ("vacuum-entropy","The entropy comparison and stability under general perturbations"),
        ("local-count","Removing the volume factor in the comparison")]),
    ("VI   Boundary response and stability",[
        ("shell-reset","Free energy of a shell reset"),
        ("reflection-path","A test on one periodic cube for reflection-positive interactions"),
        ("cover-circuit","Lifting a circuit to periodic covers"),
        ("pressure-stability","Stability of the gap under weak local fields"),
        ("fixed-fields","One fixed perturbation range and a pressure expansion"),
        ("one-scale","One scale for local preparation")]),
    ("VII  Stability under changes of the Hamiltonian",[
        ("field-stability","Arbitrary finite-range fields in an enlarged perturbation ball"),
        ("filtered-fields","Spatially varying filtered fields"),
        ("quantum-flow","Transporting the entire spectrum under temperature changes"),
        ("entropy-flow","Transporting the quadratic entropy inequality")])
]
navy="#133350"
teal="#006669"
light="#EAF4F3"
ink="#182F41"
gray="#53687B"
rule="#C9D7DE"

def label(c,x,y,s,f="Helvetica",pt=11,color=ink,right=False):
    if f.startswith("Helvetica"):
        f="VeraB" if f.endswith("Bold") else "Vera"
        pt*=.94
    c.setFont(f,pt)
    c.setFillColor(HexColor(color))
    (c.drawRightString if right else c.drawString)(x,y,s)


def line(c,x,y,a,b,color=rule,w=.65):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(w)
    c.line(x,y,a,b)


def cover(c):
    label(c,58,731,"QUANTUM GIBBS SAMPLING", "Helvetica-Bold",10,teal)
    label(c,554,731,"RESEARCH DRAFT     /     DECEMBER 2026","Helvetica",9,gray,True)
    line(c,58,716,554,716,navy,1)
    label(c,56,651,"The CKG gap and", "Times-Bold",41,navy)
    label(c,56,608,"entropy decay","Times-Bold",41,navy)
    label(c,58,572,"General noncommuting Hamiltonians in fixed dimension",
          "Helvetica",15,teal)
    label(c,58,520,"Does a uniform gap force a constant or inverse polylogarithmic",
          "Times-Roman",16,ink)
    label(c,58,499,"modified logarithmic Sobolev coefficient? The gap-only step is open.",
          "Times-Roman",16,ink)
    # Specific example of the two scalar bounds, with dimensionless axes.
    label(c,58,436,"THE MISSING POWER OF THE PROBABILITY","Helvetica-Bold",10,teal)
    label(c,58,412,"Negative log conditional return probability at time one",
          "Helvetica",11,navy)
    left,right,bottom,top=81,534,225,391
    def xy(s,g):return left+(right-left)*s/20,bottom+(top-bottom)*g/5.3
    for t in [0,1,2,3,4,5]:
        x,y=xy(0,t)
        line(c,x,y,right,y,rule,.45)
        label(c,x-10,y-3,str(t),"Helvetica",8,gray,True)
    for s in [0,4,8,12,16,20]:
        x,y=xy(s,0)
        label(c,x-4,y-14,str(s),"Helvetica",8,gray)
    line(c,left,bottom,right,bottom,gray,.65)
    line(c,left,bottom,left,top,gray,.65)
    curve=c.beginPath()
    curve.moveTo(*xy(0,0))
    for i in range(1,301):
        s=i/15
        x,y=xy(s,-log(exp(-s)+exp(-1)*(1-exp(-s))))
        curve.lineTo(x,y)
    c.setStrokeColor(HexColor(navy))
    c.setLineWidth(1.9)
    c.drawPath(curve,stroke=1)
    line(c,*xy(0,0),*xy(20,5),teal,2)
    label(c,367,372,"Target with exponent 1/4","Helvetica-Bold",10,teal)
    label(c,373,264,"Gap bound with g = 1","Helvetica-Bold",10,navy)
    label(c,532,191,"Negative log Gibbs probability","Helvetica",10,gray,True)
    label(c,58,157,"The curve is the gap estimate. The line illustrates a conjectured power bound.",
          "Helvetica",10,gray)
    label(c,58,141,"For rare events the curve levels off. A bound with a fixed exponent",
          "Helvetica",10,gray)
    label(c,58,125,"would give a line of positive slope. The relaxed claim allows the slope to",
          "Helvetica",10,gray)
    label(c,58,109,"decrease as an inverse polylogarithm of the volume.","Helvetica",10,gray)
    line(c,58,79,554,79)
    label(c,58,57,"Analytical arguments for independent review","Helvetica",9,gray)
    label(c,554,57,"Contents   /   02","Helvetica-Bold",9,teal,True)
    c.showPage()


def contents(c,starts,counts):
    index=0
    rects=[]
    for part,sets in enumerate([chapters[:5],chapters[5:]],1):
        label(c,58,727,"Contents", "Times-Bold",29,navy)
        label(c,554,730,f"{part}  /  2      Select a chapter to open its proof","Helvetica",10,teal,True)
        line(c,58,710,554,710,navy,1)
        y=680
        step=min(23, (558-33*len(sets))/sum(len(rr) for _,rr in sets))
        for group,entries in sets:
            label(c,58,y,group,"Helvetica-Bold",12,teal)
            for key,title in entries:
                index+=1
                y-=step
                label(c,60,y,f"{index:02}","Helvetica",9,gray)
                label(c,90,y,title,"Helvetica",10.3,ink)
                a=starts[key]+1
                b=a+counts[key]-1
                label(c,552,y,f"{a} - {b}","Helvetica",9,gray,True)
                rects.append((part,(55,y-5,556,y+11),starts[key],None))
            y-=33
        assert y>=106,y
        line(c,58,115,554,115)
        button="Continue to paths and stability" if part==1 else "Return to mixing and spectral tests"
        label(c,58,92,button,"Helvetica-Bold",10,teal)
        rects.append((part,(55,82,317,108),3-part,None))
        label(c,58,56,"Each chapter uses its own equation numbers and gives its sources at the end.",
              "Helvetica",9,gray)
        label(c,554,56,f"0{1+part}","Helvetica-Bold",10,teal,True)
        c.showPage()
    return rects


def foot(i,n):
    data=BytesIO()
    c=Canvas(data,pagesize=(612,792),invariant=1)
    c.setFillColorRGB(1,1,1)
    c.rect(65,37,482,18,fill=1,stroke=0)
    label(c,75,45,"CKG     /     NONCOMMUTING INTERACTIONS", "Helvetica",8.1,gray)
    label(c,360,45,"CONTENTS","Helvetica-Bold",8,teal)
    label(c,450,45,f"CH. {i:02}","Helvetica",8,gray)
    label(c,537,45,str(n),"Helvetica-Bold",10,navy,True)
    c.showPage()
    c.save()
    return PdfReader(BytesIO(data.getvalue())).pages[0]


def assemble():
    docs={key:PdfReader(base/(key+".pdf")) for _,rows in chapters for key,_ in rows}
    starts={}
    counts={}
    count=3
    for docname,doc in docs.items():
        starts[docname]=count
        counts[docname]=len(doc.pages)
        count+=len(doc.pages)
    data=BytesIO()
    design=Canvas(data,pagesize=(612,792),invariant=1)
    cover(design)
    ct=contents(design,starts,counts)
    design.save()
    writer=PdfWriter()
    writer.add_metadata({"/Title":"The CKG gap and entropy decay",
                         "/Subject":"General noncommuting Hamiltonians in fixed dimension"})
    writer.page_mode="/UseOutlines"
    writer.page_layout="/OneColumn"
    for page in PdfReader(BytesIO(data.getvalue())).pages:
        writer.add_page(page)
    links=[(0,(395,47,556,75),1,None)]
    links.extend(ct)
    page_one={k for _,rows in chapters[:5] for k,_ in rows}
    for chapter,(name,doc) in enumerate(docs.items(),1):
        for i,page in enumerate(doc.pages):
            j=i+starts[name]
            page=writer.add_page(page)
            assert page.mediabox.width==612 and page.mediabox.height==792
            page.merge_page(foot(chapter,j+1))
            links.append((j,(354,38,417,55),1 if name in page_one else 2,None))
            # Resolve LaTeX goto labels now, before similarly named labels
            # from another chapter could shadow them.
            for a in page.get("/Annots",[]):
                obj=a.get_object()
                action=obj.get("/A")
                if action is None:continue
                action=action.get_object()
                if action.get("/S")=="/GoTo":
                    spec=doc.named_destinations[str(action["/D"])]
                    local=doc.get_destination_page_number(spec)
                    assert local is not None and local>=0
                    dest=starts[name]+local
                    top=float(spec.get("/Top",731))
                    links.append((j,tuple(obj["/Rect"]),dest,min(792,top+30)))
                    obj[NameObject("/Subtype")]=NameObject("/Unused")
                elif action.get("/S")=="/GoToR":
                    dest=starts[Path(action.get("/F")).stem]
                    links.append((j,tuple(obj["/Rect"]),dest,None))
                    obj[NameObject("/Subtype")]=NameObject("/Unused")
                else: assert action.get("/S")=="/URI",action
            if "/Annots" in page:
                a=page["/Annots"]
                for k in range(len(a)-1,-1,-1):
                    if a[k].get_object().get("/Subtype")=="/Unused":a.pop(k)
    writer.add_outline_item("Contents",1)
    number=0
    for group,rows in chapters:
        parent=writer.add_outline_item(group,starts[rows[0][0]],is_open=True,bold=True)
        for name,title in rows:
            number+=1
            node=writer.add_outline_item(f"{number:02}  {title}",starts[name],parent=parent,is_open=False)
            doc=docs[name]
            for dest in doc.outline:
                if isinstance(dest,list):continue
                top=float(dest.get("/Top",731))
                writer.add_outline_item(dest.title,starts[name]+doc.get_destination_page_number(dest),
                                        parent=node,fit=Fit.xyz(0,min(792,top+30),None))
    for i,rect,target,top in links:
        assert target>=0 and target<count
        writer.add_annotation(i,Link(rect=rect,target_page_index=target,
                                fit=Fit.xyz(0,top if top is not None else 792,None)))
    writer.compress_identical_objects(remove_duplicates=True,remove_unreferenced=True)
    writer.write(str(outfile))
    pdf=PdfReader(outfile)
    assert len(pdf.pages)==count
    dests={p.indirect_reference.idnum for p in pdf.pages}
    ninner,nouter=0,0
    for pg in pdf.pages:
        for a in pg.get("/Annots",[]):
            ob=a.get_object()
            if ob.get("/Subtype")!="/Link": continue
            if "/Dest" in ob:
                assert ob["/Dest"][0].idnum in dests
                ninner+=1
            elif "/A" in ob:
                assert ob["/A"]["/S"]=="/URI"
                nouter+=1
            else:raise ValueError(ob)
    assert ninner==len(links)
    print(f"{count} pages, {ninner} internal links, {nouter} external links")
    print({k:starts[k]+1 for k in docs})
    print(outfile)


if __name__=="__main__":assemble()
