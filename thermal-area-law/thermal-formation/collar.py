"""Render the figure for formation.tex. Run from this directory."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
Path('tmp/pdfs').mkdir(parents=True, exist_ok=True)
c=canvas.Canvas('tmp/pdfs/collar.pdf',pagesize=(480,70))
c.setTitle('Recovering the doubled region from the collar')
ink,sea,blue,gray='#183347','#00685F','#2C5485','#536674'
def label(x,y,title,colour=ink,bold=False,size=10):
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    c.setFillColor(HexColor(colour))
    c.drawCentredString(x,y,title)
def block(x,w,text,color,bg):
    c.setFillColor(HexColor(bg))
    c.roundRect(x,26,w,24,3,fill=1,stroke=0)
    label(x+w/2,34,text,color,True,10.5)
def bracket(x,y,end,colour):
    c.setLineWidth(.8)
    c.setStrokeColor(HexColor(colour))
    c.lines([(x,y+3,x,y),(x,y,end,y),(end,y,end,y+3)])
block(1,95,'Region A',ink,'#E6EBEF')
block(99,116,'Collar L',sea,'#DBF1EC')
block(218,159,'Rest of F',gray,'#EFF1F3')
block(380,99,'Region C',blue,'#E4EDF8')
bracket(100,20,214,sea)
bracket(381,20,478,blue)
label(157,6,'Local channel outputs A and its copy',sea,True,9.5)
label(429.5,6,'Keep C',blue,True,9.5)
label(48.5,57,'Removed',gray,False,9)
label(157,57,'Input',sea,True,9)
label(297.5,57,'Traced out',gray,False,9)
label(429.5,57,'Input',blue,True,9)
c.showPage()
c.save()
