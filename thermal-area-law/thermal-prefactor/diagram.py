from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as col
from pathlib import Path
Path('tmp/pdfs').mkdir(exist_ok=True,parents=True)
c=canvas.Canvas('tmp/pdfs/layout.pdf',pagesize=(484,154))
ink,teal,slate,light,blue,ochre='#142D43','#00685F','#496074','#E5F3EF','#2A5380','#9E571B'
def text(x,y,txt,color=ink,size=10,b=False,center=False):
    c.setFillColor(col(color)); c.setFont('Helvetica-Bold' if b else 'Helvetica',size)
    (c.drawCentredString if center else c.drawString)(x,y,txt)
def line(x,y,X,Y,color,w=1):
    c.setLineWidth(w); c.setStrokeColor(col(color)); c.line(x,y,X,Y)
def dot(x,y,color,r=2.3):
    c.setFillColor(col(color));c.circle(x,y,r,fill=1,stroke=0)
def box(x,y,w,h,color):
    c.setFillColor(col(color)); c.roundRect(x,y,w,h,3,stroke=0,fill=1)
box(2,2,79,79,light)
box(2,132,294,16,'#E4EDF6')
text(12,137,'C',blue,10,True)
for j in range(0,6):
    line(11,12+j*12,71,12+j*12,teal,1.1)
    for k in range(0,6):dot(11+k*12,j*12+12,teal,1.9)
    if j<5:
        x=11 if j%2==0 else 71
        line(x,12+12*j,x,24+12*j,teal,1.1)
line(71,72,71,95,teal,1.2)
line(71,95,287,95,teal,1.2)
dot(71,95,slate)
for j in range(36):
    x=77+j*6
    dot(x,95,teal,1.85)
    if 8<=j<=17:
        line(x,98,x,108,blue,1.1);line(x,118,x,139,blue,1.1)
        for y in [110,113,116]:dot(x,y,blue,.48)
        dot(x,140,blue,2.0)
        dot(x,102,blue,1.5);dot(x,124,blue,1.5)
text(40,89,'A',teal,10,True,True)
text(177,75,'Output sites',teal,10,True,True)
text(177,58,'One chain per selected site',slate,9,False,True)
text(177,44,'The vertical distance is compressed.',slate,8,False,True)
line(306,6,306,147,'#CEDADF',.6)
for y,head,note,color in [(134,'Distant row C','Keep the far spins of the chains.',blue),(84,'Discarded buffer','Trace out the output sites and',ink),(27,'Square A','Keep the first half of the data',teal)]:
    text(319,y,head,color,10,True)
    text(319,y-13,note,slate,9)
text(319,58,'all interior chain spins.',slate,9)
text(319,1,'when the local test succeeds.',slate,9)
c.showPage();c.save()
