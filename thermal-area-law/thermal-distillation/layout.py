from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
Path('tmp/pdfs').mkdir(exist_ok=True,parents=True)
c=canvas.Canvas('tmp/pdfs/registers.pdf',pagesize=(476,110))
c.setTitle('One column distributes its qubits among separate XX chains')
ink='#152F47'; teal='#00665C'; blue='#245180'; dark='#526276'; gray='#C1D1D0'; ochre='#90501C'
def txt(x,y,s,color=ink,size=9,b=False):
    c.setFont('Helvetica-Bold' if b else 'Helvetica',size); c.setFillColor(HexColor(color))
    c.drawCentredString(x,y,s)
def ln(x,y,u,v,color,w=1):
    c.setStrokeColor(HexColor(color)); c.setLineWidth(w); c.line(x,y,u,v)
def dot(x,y,color,r=2):
    c.setFillColor(HexColor(color)); c.circle(x,y,r,stroke=0,fill=1)
def rect(x,y,w,h,col):
    c.setFillColor(HexColor(col)); c.roundRect(x,y,w,h,3,stroke=0,fill=1)
rect(0,20,111,88,'#E4F3EE');rect(113,20,299,88,'#F0F3F5');rect(414,20,61,88,'#E3EDF7')
txt(55,94,'Region A',teal,10,True);txt(262,94,'Discarded buffer',dark,10,True);txt(444,94,'End spins',blue,10,True)
ln(12,56,137,56,teal,1.5)
for i in range(6):
    dot(12+17*i,56,teal,4.2)
for u,v in [(137,56),(183,39),(183,73)]:
    offs=17 if u==137 else 8.5
    for y in (v-offs,v+offs):
        ln(u,v,u+46,y,dark,1)
        dot(u+46,y,ink,3)
    dot(u,v,ink,3)
for i in range(4):
    y=30.5+17*i
    ln(229,y,267,y,ochre,1.3);dot(267,y,ochre,2.8)
    ln(270,y,329,y,blue,1.1);ln(362,y,443,y,blue,1.1)
    for z in [286,306,326,366,386,406]: dot(z,y,blue,2.2)
    for z in [340,346,352]: dot(z,y,blue,.66)
    dot(443,y,blue,4.1)
txt(55,6,'Core registers',teal,9,True)
txt(182,6,'Address tree',dark,9,True)
txt(346,6,'Independent XX chains',blue,9,True)
c.showPage();c.save()
