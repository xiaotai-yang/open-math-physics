"""Build a navigable review copy of the manuscripts with an original reading guide.

Requires ReportLab 4 and pypdf 6. No files outside the given input folder
are used. Run with python assemble.py [folder_with_pdfs] [output.pdf].
"""
import sys
from pathlib import Path
from io import BytesIO
from reportlab import rl_config
rl_config.useA85 = 0
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.pdfmetrics import stringWidth
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
from pypdf import PdfReader,PdfWriter
from pypdf.generic import NameObject,TextStringObject,ArrayObject
from pypdf.constants import PageLabelStyle
from pypdf.annotations import Link

root=Path(__file__).resolve().parent
src=Path(sys.argv[1]) if len(sys.argv)>1 else root/"output"/"pdf"
dest=Path(sys.argv[2]) if len(sys.argv)>2 else src/"gibbs-depth-review.pdf"
docs=[
    ("E","entropy","An entropy comparison for the full square"),
    ("C","corridor","A local test for two boundary strips"),
    ("D","elementary-depth","Nearest-neighbor circuits and the weak grid"),
    ("H","honeycomb","The honeycomb spin ensemble"),
    ("S","stability","Pauli line graphs and stability to perturbations"),
    ("O","openings","Larger openings and the probability of records"),
]
ink="#122B43";teal="#006A65";gray="#445E70";amber="#93501B";rule="#C5D4D9"
light="#EAF4F2";shade="#F4F7F8";gold="#F8E7CA";blue="#155F8C"
buf=BytesIO()
c=Canvas(buf,pagesize=(612,792),pageCompression=1,invariant=1)
links=[]
def rgb(s):return HexColor(s)
def box(x,y,w,h,color):
    c.setFillColor(rgb(color));c.rect(x,y,w,h,stroke=0,fill=1)
def line(x,y,x1,y1,color=rule,width=.6):
    c.setStrokeColor(rgb(color));c.setLineWidth(width);c.line(x,y,x1,y1)
def text(x,y,s,sz=10,col=ink,font="Helvetica",right=False):
    c.setFillColor(rgb(col));c.setFont(font,sz)
    assert "\n" not in s
    if right:c.drawRightString(x,y,s)
    else:c.drawString(x,y,s)
def p(x,y,w,s,sz=11.2,lead=15,col=ink,font="Times-Roman"):
    style=ParagraphStyle("p",fontName=font,fontSize=sz,leading=lead,textColor=rgb(col))
    paragraph=Paragraph(s,style)
    _,h=paragraph.wrap(w,700)
    paragraph.drawOn(c,x,y-h)
    return y-h
def header(i,lab):
    text(56,750,"MATHEMATICAL PHYSICS     /     2D GIBBS STATES",8,teal,"Helvetica-Bold")
    text(556,750,lab.upper(),8,gray,"Helvetica-Bold",True)
    line(56,738,556,738)
    line(56,51,556,51)
    text(56,34,"Research draft for independent review     /     18 December 2026",8,gray)
    text(556,34,f"Guide   {i} / 3",8,teal,"Helvetica-Bold",True)
def link(page,key,num,rect):links.append((page-1,key,num,rect))
def jump(page,key,num,x,y,name):
    text(x,y,name,9.3,blue,"Helvetica-Bold")
    w=stringWidth(name,"Helvetica-Bold",9.3)
    line(x,y-2,x+w,y-2,blue,.35)
    link(page,key,num,(x-2,y-5,x+w+2,y+10))
def polygon(pts,fill,edge=None):
    cur=c.beginPath();cur.moveTo(*pts[0])
    for u,v in pts[1:]:cur.lineTo(u,v)
    cur.close()
    c.setFillColor(rgb(fill))
    if edge:c.setStrokeColor(rgb(edge))
    c.drawPath(cur,stroke=int(edge is not None),fill=1)
header(1,"Problem and results")
text(56,699,"Nearest-neighbor depth for",28,ink,"Times-Bold")
text(56,667,"two-dimensional Gibbs states",28,ink,"Times-Bold")
box(56,598,500,48,light)
box(56,598,3,48,teal)
text(70,627,"A proposed proof of polylogarithmic elementary depth",12,teal,"Helvetica-Bold")
text(70,609,"The argument for the full square and its companion drafts need independent review.",10,ink)
y=p(56,582,500,"Fix the local dimension, interaction range and strength of the dimensionless Hamiltonian <i>K</i> = <font name='Symbol'>β</font><i>H</i>. The question asks for a convex combination of pure outputs that approximates the Gibbs state to global trace distance <font name='Symbol'>ε</font> after averaging. Each branch starts from the same product state. Its only operations are one-site and nearest-neighbor two-site unitaries on the original spins.")
assert y>511,y
text(56,492,"Target depth",11,ink,"Helvetica-Bold")
text(181,492,"Weak",9,teal,"Helvetica-Bold")
text(218,492,"poly(E)",11,ink,"Times-Italic")
text(300,492,"Strong",9,teal,"Helvetica-Bold")
text(344,492,"O(E)",11,ink,"Times-Italic")
p(425,505,132,"<i>E</i> = log(2<i>L</i>/<font name='Symbol'>ε</font>)",11.5,14,gray)
line(56,477,556,477)
text(56,449,"Reading the proposed proof",16,ink,"Times-Bold")
rows=[
    ("E",1,"The general square",
     "Theorem 1 proposes polynomial depth in E for arbitrary bounded finite-range interactions at fixed temperature. The classical mixture need not be efficiently samplable."),
    ("E",4,"Two marginal constraints",
     "A conditional extension of one boundary protects the joint overlap. The entropy calculation charges the information that remains after keeping a quantum buffer."),
    ("E",13,"The comparison with arbitrary fields",
     "Section 6 keeps the terminal operation on the original matrix. Its two locality estimates are important points for independent review."),
    ("E",21,"A logarithmic block diameter",
     "A second construction uses a constant number of layers with blocks of diameter O(E). The unitary on each block is chosen by a purification overlap."),
    ("O",11,"Returning all temporary sites",
     "The older construction uses a separate thermal region to implement the replacement of a temporary disk. The new proof supplies the comparison that construction needs.")
]
for i,item in enumerate(rows):
    key,num,title,body=item[:4]
    if len(item)>4:body+="<font name='Symbol'>ε</font>). Both bounds are polylogarithmic when <i>w</i> = O(log <i>E</i>)."
    y=426-65*i
    text(56,y,title,10.7,teal,"Helvetica-Bold")
    end=p(56,y-6,427,body,10.9,13.1)
    assert end>=y-47,(end,y)
    jump(1,key,num,504,y,f"{key} {num}")
    if i<4:line(56,y-52,556,y-52)
p(56,103,494,"The strong target of O(E) elementary depth remains open. The page codes link to the numbered pages of each draft.",9.5,12,gray,"Helvetica")
c.showPage()

header(2,"The local question")
text(56,695,"A test on two opposite boundaries",24,ink,"Times-Bold")
end=p(56,676,500,"The main reduction isolates a corridor between neighboring regions. The matrix <i>W</i> is obtained by contracting the corridor density against the two interface operations, leaving two external boundary registers open. This is a test of the average, so different pure resolutions of the same density give the same <i>W</i>.")
assert end>610,end
box(56,488,500,117,shade)
def region(factor,color):
    a=[(92,547+10*factor),(180,547+26*factor),(432,547+26*factor),(520,547+10*factor)]
    polygon(a+[(x,1094-y) for x,y in reversed(a)],color)
region(1.35,"#A7CBDA");region(1.0,"#D1EDE5");region(.42,"#F4D293")
for x in (69,493):
    box(x,526,50,42,"#FFFFFF")
    c.setStrokeColor(rgb(ink));c.rect(x,526,50,42,stroke=1,fill=0)
    text(x+7,544,"Opening",9,ink,"Helvetica")
text(242,590,"Upper boundary register",9.5,blue,"Helvetica-Bold")
text(242,495,"Lower boundary register",9.5,blue,"Helvetica-Bold")
text(263,544,"Central corridor",10,amber,"Helvetica-Bold")
jump(2,"C",14,56,468,"Averaged test   C 14")
jump(2,"C",26,221,468,"Binary witnesses   C 26")
jump(2,"C",30,399,468,"PPT variant   C 30")
text(56,434,"A uniform comparison",15,teal,"Times-Bold")
p(56,419,500,"The required estimate compares <i>W</i> with a positive sum of products of matrices on the two strips. It must hold even on entangled tests that give very small probabilities. Classical correlations between the two sides are allowed.")
box(56,318,500,42,light)
text(70,334,"The proposed proof compares the two test weights directly.",11.3,teal,"Helvetica-Bold")
end=p(56,304,500,"Theorem 2 uses an entropy inequality after averaging over records. A first measurement bounds the loss from discarding information. A second measurement defines a trial state for a free energy comparison. The two records have different roles. Neither appears as a measurement in a prepared circuit.")
assert end>238,end
jump(2,"E",2,56,224,"Local comparison   E 2")
jump(2,"E",7,222,224,"Two measurements   E 7")
jump(2,"E",20,399,224,"Conclusion   E 20")
line(56,205,556,205)
text(56,181,"How to read the earlier reductions",15,ink,"Times-Bold")
p(56,166,500,"The earlier drafts give separate sufficient conditions. Their statements about open tests concern those arguments. The new approach compares the outer matrix directly, so it does not assume a bound on the inner matrix in the earlier opening construction.")
jump(2,"O",7,56,82,"Inner matrix   O 7")
jump(2,"C",34,222,82,"Energy test   C 34")
jump(2,"D",64,399,82,"Weak grid   D 64")
c.showPage()

header(3,"Reading and verification")
text(56,697,"Where to check the arguments",24,ink,"Times-Bold")
p(56,677,500,"The page labels in the viewer use the section letters below. Printed page numbers restart in each manuscript. The source archive also contains the earlier diameter draft used for polar and measurement estimates.",11.2,14.4)
for j,(key,file,label) in enumerate(docs):
    y=615-35*j
    box(56,y-5,24,23,light)
    text(63,y+2,key,12,teal,"Helvetica-Bold")
    text(91,y+3,label,11,ink,"Helvetica-Bold")
    jump(3,key,1,490,y+3,"Open")
    line(56,y-16,556,y-16)
text(56,403,"Three checks with broad consequences",15,teal,"Times-Bold")
for y,tag,name,k,num,s in [
 (377,"1","The base comparison","D",67,"The trace over whole cells must preserve the matrix identity linking the two orientations. Tracing out arbitrary parts of cells would not give that identity."),
 (317,"2","The weighted propagation estimate","E",16,"An error from an inward cut is later conjugated by a whole layer. The bound must survive that conjugation, uniformly in the two fields."),
 (257,"3","The temporary disk","O",11,"The old disk can be entangled with other spins. The channel used to absorb it must therefore control its entire input space, including a reference.")]:
    text(56,y,tag,10,amber,"Helvetica-Bold")
    text(78,y,name,10,ink,"Helvetica-Bold")
    jump(3,k,num,493,y,f"{k} {num}")
    p(78,y-6,410,s,10.6,13)
line(56,202,556,202)
text(56,177,"What the calculations establish",15,ink,"Times-Bold")
p(56,162,500,"Integer bounds certify 16 separable and eight entangled pairs of end columns in small two-row ladders. The other checks test matrix identities and negative controls in floating point. None certifies the uniform estimates as system size grows. The proofs are analytical drafts, with no independent review or proof-assistant verification.",11.1,14.5)
jump(3,"C",40,56,82,"Ladder certificates   C 40")
jump(3,"O",17,234,82,"Factorization   O 17")
text(556,82,"Prepared with OpenAI Codex",8.6,gray,"Helvetica",True)
c.showPage()
c.save()
guide=PdfReader(BytesIO(buf.getvalue()))
writer=PdfWriter()
writer.add_metadata({"/Title":"Nearest-neighbor depth for two-dimensional Gibbs states | Research drafts","/Subject":"A proposed entropy argument, geometric bound and companion research notes"})
for pg in guide.pages:writer.add_page(pg)
writer.add_outline_item("Guide and current status",0,bold=True)
writer.add_outline_item("The local comparison",1)
writer.add_outline_item("Reading and verification",2)
writer.set_page_label(0,2,PageLabelStyle.DECIMAL,prefix="Guide ",start=1)
offset={}
readers=[]
for key,file,label in docs:
    r=PdfReader(src/(file+".pdf"))
    readers.append(r)
    start=len(writer.pages);offset[key]=start
    for pg in r.pages:
        out=writer.add_page(pg)
        for linkref in out.get('/Annots',[]):
            a=linkref.get_object()
            if "/A" in a:
                action=a["/A"]
                if action.get('/S')=='/GoTo' and isinstance(action.get('/D'),str):
                    old=str(action["/D"])
                    assert old in r.named_destinations
                    action[NameObject("/D")]=TextStringObject(key+"."+old)
    for target,item in r.named_destinations.items():
        n=r.get_destination_page_number(item)
        assert 0<=n<len(r.pages)
        arr=ArrayObject([writer.pages[start+n].indirect_reference]+list(item.dest_array[1:]))
        writer.add_named_destination_array(TextStringObject(key+"."+target),arr)
    writer.set_page_label(start,start+len(r.pages)-1,PageLabelStyle.DECIMAL,prefix=key+" ",start=1)
    top=writer.add_outline_item(f"{key}   {label}",start,bold=True,is_open=False)
    def outline(seq,parent):
        cur=parent
        for e in seq:
            if isinstance(e,list):outline(e,cur)
            else:
                n=r.get_destination_page_number(e)
                if n is not None and n>=0:
                    cur=writer.add_outline_item(e.title,start+n,parent=parent,is_open=False)
    outline(r.outline,top)
for pnum,k,num,area in links:
    writer.add_annotation(pnum,Link(rect=area,target_page_index=offset[k]+num-1))
dest.parent.mkdir(parents=True,exist_ok=True)
with dest.open('wb') as f:writer.write(f)
r=PdfReader(dest)
a=r.named_destinations
total=0
for pg in r.pages:
    for ref in pg.get("/Annots",[]):
        l=ref.get_object()
        if "/A" in l and '/D' in l["/A"]:
            d=l["/A"]["/D"]
            if isinstance(d,str):assert d in a
        if '/Dest' in l:
            page=l['/Dest'][0]
            assert page.idnum in {p.indirect_reference.idnum for p in r.pages}
        total+=1
for pnum,k,num,_ in links:
    assert r.page_labels[offset[k]+num-1]==k+" "+str(num)
print("Pages",len(r.pages),"link annotations",total,"destinations",len(a))
