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
dest=Path(sys.argv[2]) if len(sys.argv)>2 else src/"gibbs-review.pdf"
docs=[
    ("T","temperature","Temperature dependence and the cost across a cut"),
    ("L","lower","Depth obstruction at a fixed positive temperature"),
    ("U","logarithmic","Logarithmic upper bound and its assumptions"),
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
    text(56,34,"Research draft for independent review     /     19 December 2026",8,gray)
    text(556,34,f"Guide   {i} / 3",8,teal,"Helvetica-Bold",True)
def link(page,key,num,rect):links.append((page-1,key,num,rect))
def jump(page,key,num,x,y,name):
    text(x,y,name,9.3,blue,"Helvetica-Bold")
    w=stringWidth(name,"Helvetica-Bold",9.3)
    line(x,y-2,x+w,y-2,blue,.35)
    link(page,key,num,(x-2,y-5,x+w+2,y+10))
# Front matter uses standard PDF fonts. Every section has an independent
# page label, destination namespace and nested outline in the assembled copy.
BETA="<font name='Symbol'>β</font>"
EPS="<font name='Symbol'>ε</font>"
ALPHA="<font name='Symbol'>α</font>"
def checked(x,y,w,s,stop,sz=11.4,lead=14.4,col=ink,font="Times-Roman"):
    z=p(x,y,w,s,sz,lead,col,font)
    assert z>=stop,(round(z,2),stop,s[:55])
    return z
def chip(y,key,tone):
    box(56,y-3,28,27,tone)
    text(65,y+4,key,14,"#FFFFFF","Helvetica-Bold")
def heading(i,title):
    text(56,698,title,25,ink,"Times-Bold")
    assert stringWidth(title,'Times-Bold',25)<504
def side_link(i,code,num,y):
    jump(i,code,num,510,y,f"{code} {num}")

header(1,"Reading guide")
text(56,701,"Local circuit depth of",29,ink,"Times-Bold")
text(56,666,"two-dimensional Gibbs states",29,ink,"Times-Bold")
text(56,640,"Temperature dependence and size dependence",12,teal,"Helvetica-Bold")
checked(56,622,500,"This reading copy brings together three proposed arguments. The two lower bounds use different Hamiltonians and different limits. The upper bound assumes a fixed local dimension, interaction range and incident strength at a fixed temperature.",559,12.3,16.3)
box(56,477,500,77,light)
box(56,477,3,77,teal)
text(70,533,"Preparation model",10.7,teal,"Helvetica-Bold")
checked(70,526,474,"Each branch starts in a product state on the original spins. A layer consists of disjoint one-spin and nearest-neighbor two-spin unitaries. The cost is the maximum branch depth. The trace-distance error is measured on the full state after averaging over classical choices.",481,11.3,14.2)
text(56,448,"Three questions",16,ink,"Times-Bold")
rows=[
  ("T",teal,"What changes as the temperature falls?",
   "The square-root law controls entanglement per boundary edge. A separate two-dimensional construction gives an exponential obstruction to a uniform depth bound as inverse temperature grows."),
  ("L",blue,"Can depth stay constant at fixed temperature?",
   "An inhomogeneous qubit family gives a proposed worst-case lower bound of order log L / log log L. The witness tolerates arbitrary shared classical randomness."),
  ("U",ink,"When is logarithmic depth sufficient?",
   "The proposed upper bound covers fixed and inverse-polynomial error, with a much wider precision range. The proof depends on earlier work on the fixed-scale thermal ensemble.")
]
for j,(key,col,title,body) in enumerate(rows):
    y=413-84*j
    chip(y-6,key,col)
    text(100,y,title,11.0,ink,"Helvetica-Bold")
    checked(100,y-9,378,body,y-58,11.3,14)
    side_link(1,key,1,y)
    if j<2:line(56,y-64,556,y-64)
box(56,93,500,78,shade)
text(70,150,"Status of the arguments",10.7,amber,"Helvetica-Bold")
checked(70,143,471,"The drafts have not received independent mathematical review. The companion archive contains the editable sources, the earlier dependencies and finite checks. Those checks establish consistency on the inputs tested.",99,11.2,14)
text(56,71,"Blue page references and the PDF bookmarks open the corresponding sections.",9.2,gray)
c.showPage()

header(2,"Lower bounds and temperature")
heading(2,"Two meanings of temperature dependence")
checked(56,678,500,"Write <i>L</i> for the side of the square, <i>J</i> for the incident interaction strength, and <i>b</i> = "+BETA+"<i>J</i>. The following conclusions use a fixed small trace-distance error. The lower bound for geometric depth does not use the area-law estimates.",620,11.7,15.2)
line(56,614,556,614)
text(56,588,"01",11,teal,"Helvetica-Bold")
text(86,588,"Entanglement across a cut",14,ink,"Times-Bold")
side_link(2,"T",7,588)
checked(86,576,465,"The revised area-law draft bounds a product decomposition of the thermal square root. Applied to the columns in a single product basis, it gives an exact ensemble with an entanglement bound for every cut. Its low-entropy example gives a lower bound within logarithmic factors of the square root of <i>b</i>.",505)
jump(2,"T",8,86,500,"Robust lower bound   T 8")
jump(2,"T",10,302,500,"Crossing gates   T 10")
line(56,481,556,481)
text(56,456,"02",11,teal,"Helvetica-Bold")
text(86,456,"Distance traversed by local gates",14,ink,"Times-Bold")
side_link(2,"T",3,456)
checked(86,444,465,"Two paths with the same endpoints and a loop enclosing one end give a local test. A shallow circuit cannot make both observables nearly certain. A thermal entropy estimate bounds the number of failed checks even in the presence of noncommuting terms.",380)
box(86,313,470,68,light)
checked(100,371,443,"For any fixed 0 &lt; "+ALPHA+" &lt; 1, the construction gives a lower bound proportional to min{<i>L</i>, exp("+ALPHA+"<i>b</i>)} with a fixed range chosen for that exponent. Taking <i>L</i> comparable to exp("+ALPHA+"<i>b</i>) excludes any polynomial prefactor in <i>b</i> multiplying a fixed power of log <i>L</i>.",317,11.3,14.5)
jump(2,"T",4,86,292,"Geometry   T 4")
jump(2,"T",5,222,292,"Defect density   T 5")
jump(2,"T",6,392,292,"Depth test   T 6")
line(56,273,556,273)
text(56,249,"03",11,teal,"Helvetica-Bold")
text(86,249,"Increasing size at one fixed temperature",14,ink,"Times-Bold")
side_link(2,"L",1,249)
checked(86,236,465,"The previous example saturates at a temperature-dependent length. A different argument uses high-energy endpoint states to detect a very small entanglement signal at arbitrarily large distances. Repeating the test on separated regions produces a lower bound that grows with <i>L</i>.",165)
jump(2,"L",2,86,160,"Patch layout   L 2")
jump(2,"L",6,222,160,"Response functions   L 6")
jump(2,"L",8,392,160,"Certificate   L 8")
line(56,139,556,139)
checked(56,124,500,"A matching temperature-dependent upper bound is open. The uniform lower bound alone does not fix the coefficient of log <i>L</i> at fixed <i>b</i> when the threshold size can depend arbitrarily on <i>b</i>.",67,10.8,13.6,gray)
c.showPage()

header(3,"Upper bound and verification")
heading(3,"Scope of the upper bound")
box(56,582,500,89,light)
box(56,582,3,89,teal)
text(70,651,"Proposed bound for general interactions",10.8,teal,"Helvetica-Bold")
checked(70,644,467,"Set <i>E</i> = log(2<i>L</i>/"+EPS+"). The proposed depth is at most <i>C E</i> when <i>E</i> is at most <i>L</i><super>2</super> / [1 + log(2 + <i>L</i>)]<super><i>p</i></super> for fixed constants <i>C</i> and <i>p</i>. The constants can depend on the temperature and local bounds. No efficient procedure for sampling the classical labels is asserted.",589,11.5,15)
text(56,553,"Where to read",16,ink,"Times-Bold")
locs=[
  ("U",4,"Starting assumptions","The earlier entropy and opening arguments supply the positive ensemble. Their validity is an explicit dependency."),
  ("U",23,"Collecting the terms","The cost of selecting a term includes all its addresses, signs and coefficients. Cancellation has to survive grouping."),
  ("U",31,"Testing in parallel","The new and old tests share a time interval. The condition on the encoded sublists and the timing of the controls are the main points for review."),
  ("U",43,"One precision budget","The projection calculation charges the total number of tests and the cost of the remaining operations against one cutoff."),
  ("U",53,"Reusing the physical spins","When a neighboring work patch would not fit, two regions exchange the working registers. The storage and support bounds limit the precision.")
]
for j,(key,num,title,body) in enumerate(locs):
    y=528-63*j
    text(56,y,title,10.7,teal,"Helvetica-Bold")
    checked(56,y-6,435,body,y-47,10.9,13)
    side_link(3,key,num,y)
    if j<4:line(56,y-50,556,y-50)
box(56,106,500,101,shade)
text(70,186,"Open questions",11,amber,"Helvetica-Bold")
checked(70,177,469,"The stated upper bound leaves out tolerances with <i>E</i> of order the full volume <i>L</i><super>2</super>. At fixed error a factor of order log log <i>L</i> remains between the proposed worst-case depth bounds. The temperature-dependent obstruction is a separate issue.",115,11.2,14.1)
jump(3,"U",3,56,79,"Proof map   U 3")
jump(3,"U",64,234,79,"Checks and limitations   U 64")
text(556,79,"19 December 2026",9,gray,"Helvetica",True)
c.showPage()
c.save()
guide=PdfReader(BytesIO(buf.getvalue()))
writer=PdfWriter()
writer.add_metadata({"/Title":"Local circuit depth of two-dimensional Gibbs states","/Subject":"Temperature dependence, fixed-temperature lower bound and proposed upper bound"})
for pg in guide.pages:writer.add_page(pg)
writer.add_outline_item("Guide and current status",0,bold=True)
writer.add_outline_item("Temperature and fixed-error bounds",1)
writer.add_outline_item("Upper bound and verification",2)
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
