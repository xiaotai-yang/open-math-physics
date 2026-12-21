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
dest=Path(sys.argv[2]) if len(sys.argv)>2 else src/"temperature-review.pdf"
docs=[
    [
        "CB",
        "cubic-temperature",
        "Improved bounds from two stages of openings"
    ],
    [
        "FO",
        "first-openings",
        "A polynomial number of positions on a first disk"
    ],
    [
        "PB",
        "parallel-belts",
        "Entropy comparison through many strips in parallel"
    ],
    [
        "I",
        "reduced-temperature",
        "Improved bounds and their proof dependencies"
    ],
    [
        "K",
        "paired-markov",
        "From physical conditional information to a purification"
    ],
    [
        "B",
        "strip-extension",
        "Completing the strip behind the overlap"
    ],
    [
        "R",
        "ring-transfer",
        "A disk comparison with polynomial-size openings"
    ],
    [
        "S",
        "separated-arcs",
        "Thermal propagation across separated boundary terms"
    ],
    [
        "T",
        "uniform-prefactor",
        "Previous upper bound and the final circuit estimates"
    ],
    [
        "LE",
        "local-entropy",
        "Entropy near a single opening and the next estimate"
    ],
    [
        "JT",
        "joint-tests",
        "One comparison for every admissible joint weight"
    ],
    [
        "SI",
        "scale-iteration",
        "Three layers at increasing scales"
    ],
    [
        "PL",
        "physical-labels",
        "Representing the labels on the physical spins"
    ],
    [
        "TR",
        "temperature-rate",
        "Polynomial temperature dependence of the depth coefficient"
    ],
    [
        "CT",
        "compact-test",
        "A large test with bounded work per site"
    ],
    [
        "FW",
        "fixed-width",
        "Fixed width, three layers and elementary gates"
    ],
    [
        "AW",
        "additive-width",
        "Three layers with an additive temperature cost"
    ],
    [
        "MR",
        "mixed-reserve",
        "Mixed product inputs for a positive resolution"
    ],
    [
        "ST",
        "sparse-transport",
        "Sparse changes in the input to a Gram matrix"
    ],
    [
        "RL",
        "retained-labels",
        "Local changes with retained classical labels"
    ],
    [
        "CS",
        "compressing-stars",
        "Schmidt supports and recovery on triangles"
    ],
    [
        "PC",
        "precision-coefficient",
        "A single exponential in the logarithmic coefficient"
    ],
    [
        "AT",
        "accelerated-test",
        "Exact acceptance and exponential rejection"
    ],
    [
        "LT",
        "local-triangular",
        "Local triangular reduction of a weak circuit"
    ],
    [
        "SC",
        "sparse-circuits",
        "Parallel evaluation of sparse ordered circuits"
    ],
    [
        "DI",
        "two-inputs",
        "Two sufficient finite circuit tasks"
    ],
    [
        "Z",
        "mixed-slots",
        "Replacing erasures by mixed sites"
    ],
    [
        "PS",
        "polar-scale",
        "A polar decomposition with one ill-conditioned factor"
    ],
    [
        "TC",
        "thermal-columns",
        "Normalizing a thermal column on an ordinary disk"
    ],
    [
        "BL",
        "biased-logs",
        "Two reductions to full-rank matrix logarithms"
    ],
    [
        "BC",
        "balanced-columns",
        "Product ensembles with bounded local likelihood ratios"
    ],
    [
        "UA",
        "uniform-accuracy",
        "Uniform precision up to every fixed power below area"
    ],
    [
        "EC",
        "exact-compression",
        "Exact space on the short branch"
    ],
    [
        "DT",
        "deterministic-transfer",
        "A deterministic phase for two working regions"
    ],
    [
        "XS",
        "exact-separation",
        "Exact separability at finite total volume"
    ],
    [
        "XR",
        "many-regions",
        "Many separated regions along lines and in the plane"
    ],
    [
        "Y",
        "local-repair",
        "Correcting local errors throughout the lattice"
    ],
    [
        "J",
        "inverse-blocks",
        "Exact blocks for a finite product and its inverse"
    ],
    [
        "F",
        "finite-repair",
        "Correcting a finite ensemble on the original spins"
    ],
    [
        "Q",
        "qubit-obstruction",
        "The depth obstruction on nearest-neighbor qubits"
    ],
    [
        "P",
        "point-openings",
        "Isolating mixed spins and estimating their spacing"
    ],
    [
        "H",
        "thermal-openings",
        "Gibbs states on the remaining spins"
    ],
    [
        "M",
        "thermal-workspace",
        "Work space in a known ensemble"
    ],
    [
        "C",
        "thermal-comparison",
        "Uniform comparison for general interactions"
    ],
    [
        "E",
        "elementary-reduction",
        "Elementary correction given an initial ensemble"
    ],
    [
        "L",
        "linear-reduction",
        "Conditional logarithmic schedule"
    ],
    [
        "A",
        "cut-to-circuit",
        "Cut size, precision and a finite-lattice upper bound"
    ],
    [
        "N",
        "positive-weights",
        "Exact weight of low-rank branches"
    ],
    [
        "X",
        "temperature-depth",
        "A second construction with an elementary decoder"
    ]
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
    assert stringWidth(s,font,sz)<=(x-44 if right else 568-x),s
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
    text(56,34,"Research draft for independent review     /     20 December 2026",8,gray)
    text(556,34,f"Guide   {i} / 14",8,teal,"Helvetica-Bold",True)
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
    text(70-stringWidth(key,"Helvetica-Bold",12)/2,y+5,key,12,"#FFFFFF","Helvetica-Bold")
def heading(i,title):
    text(56,698,title,25,ink,"Times-Bold")
    assert stringWidth(title,'Times-Bold',25)<504
def side_link(i,code,num,y):
    jump(i,code,num,510,y,f"{code} {num}")

header(1,"Current estimates")
text(56,698,"Temperature and circuit depth",28,ink,"Times-Bold")
text(56,664,"for two-dimensional Gibbs states",28,ink,"Times-Bold")
checked(56,638,498,"Set <i>b</i> = "+BETA+"<i>J</i> and <i>E</i> = log(2<i>L</i>/"+EPS+"). The side of the square is <i>L</i>, and <i>J</i> bounds the sum of norms of interactions incident on one spin. The interaction range and the dimension of a spin are fixed. Couplings can vary and need not commute.",580,11.8,15.5)
box(56,440,500,132,light)
box(56,440,3,132,teal)
text(71,549,"Draft bounds with the temperature costs separated",12,teal,"Helvetica-Bold")
checked(71,535,467,"<b>Block diameter</b> in three layers",513,11.6,15)
checked(293,535,252,"exp(<i>C</i>(1 + <i>b</i>)<super>3</super>) + <i>C E</i> / log(2+<i>E</i>)",513,12.4,15.2)
checked(71,508,211,"<b>Nearest-neighbor depth</b> in the",488,11.6,15)
checked(71,493,218,"precision range on guide page 9",468,11.6,15)
checked(293,508,257,"poly(1 + <i>b</i>) <i>E</i>",488,12.4,15)
checked(293,492,257,"+ exp(exp(<i>C</i>(1 + <i>b</i>)<super>3</super>))",469,12.4,15)
jump(1,"TR",1,71,455,"TR 1   Depth and its assumptions")
jump(1,"SI",1,293,455,"SI 1   Three-layer diameter")
text(56,411,"What changed",15.5,ink,"Times-Bold")
checked(56,398,497,"The temperature exponentials are now separate additive costs. The three-layer estimate also saves a logarithmic factor in width. The fixed-temperature block circuit on guide page 13 has total diameter at most a single exponential plus a polynomial in <i>b</i> times <i>E</i>. Guide page 14 gives the proof map.",322,11.6,15.1)
text(56,307,"What is established separately",15.5,ink,"Times-Bold")
checked(56,294,500,"A noncommuting nearest-neighbor qubit family requires depth at least a constant times <b>min{<i>L</i>,&nbsp;exp(<i>b</i>/35000)}</b> at fixed error. This rules out a universal exponential of the square root of <i>b</i> multiplying any fixed power of <i>E</i>. An upper bound exp(<i>C</i>(1 + <i>b</i>)) <i>E</i> remains open.",222,11.5,15)
jump(1,"Q",1,56,213,"Q 1   Obstruction")
jump(1,"Q",4,224,213,"Q 4   Flux bound")
jump(1,"Q",7,389,213,"Q 7   Circuit test")
box(56,84,500,108,shade)
text(70,169,"Scope and review status",10.6,amber,"Helvetica-Bold")
checked(70,157,467,"A branch prepares a pure state on the original spins. Cost is the maximum over labels and error is the global trace distance after averaging. The new bounds use the earlier analytical arguments. The elementary bound also needs the previous coherent circuit schedules. The finite checks test individual identities. Independent proof review is still needed.",88,11.2,14.2)
jump(1,"PL",1,56,64,"PL 1   The physical scale step")
text(556,64,"Use the blue links or bookmarks to navigate.",9.1,gray,"Helvetica",True)
c.showPage()

header(2,"Reading order")
heading(2,"The underlying construction")
text(56,673,"CB replaces the disk step of I. These six manuscripts supply the rest of the argument.",10,gray)
desc=[
 "Use this for the main geometry, the corridor comparison and return to circuits. The two families of exceptional regions use different separations.",
 "A strip interpolation controls the unrotated Petz product. Ordering the sites by clearance gives separate costs near the ends and on the long sides.",
 "Keep a second strip of physical spins on the long parts. Uhlmann extension fills gaps at the ends. Relative entropy compares the two variational costs.",
 "A measurement on an actual thermal vector supplies the arc constraints. The positive trial uses a local change of the Hamiltonian at each failed position.",
 "Long terms can transmit across one interval. Duhamel iteration through many intervening lines bounds their effect across a region. Section 5 proves the physical return identity.",
 "The original two- and three-exponential estimates are retained for comparison. The new proof uses the ordinary thermal estimates and the final scheduling argument here."
]
for j,((key,file,title),body) in enumerate(zip(docs[3:9],desc)):
    y=633-j*73
    chip(y-8,key,teal if j<5 else amber)
    text(98,y,title,10.4,ink,"Helvetica-Bold")
    checked(98,y-7,401,body,y-50,10.6,12.9)
    side_link(2,key,1,y)
    if j<5:line(98,y-56,556,y-56)
box(56,72,500,132,shade)
text(70,182,"Where independent checks matter most",11.2,amber,"Helvetica-Bold")
checked(70,168,467,"The first issue is whether the measured registers stay on the required side of each cut, including the short ends. Next check the weighted comparison in the presence of arbitrary arc terms. Finally review the exact restoration of the temporary sites and the simultaneous controlled operations used for the first power of the logarithm.",98,11.1,14.3)
jump(2,"R",7,70,87,"R 7   Conditioning")
jump(2,"S",4,216,87,"S 4   Weighted estimate")
jump(2,"I",10,399,87,"I 10   Restoration")
c.showPage()

header(3,"Related results")
heading(3,"Lower bounds and supporting estimates")
text(56,671,"These manuscripts have their own hypotheses. The circuit reductions E and L are conditional.",10,gray)
desc=[
 "A spin rotation and a bound for all defect patterns give a lower bound for the full Gibbs state. The proof covers both periodic and open squares.",
 "The general positive decomposition places mixed spins at an exponential spacing in b. Sections 6 and 7 determine its temperature exponent and bound the entropy.",
 "The residual filters are absorbed into the Hamiltonian. Each added interaction is small and decays in strength with its radius.",
 "Thermal columns allow reversible extraction of blank spins, conditional on having those columns available. The theorem gives a rate for the space supplied.",
 "A sequence of local changes begins at a length exponential in b. The norm of each later change decreases as an exponential of minus its length times its logarithm.",
 "A specified initial unitary ensemble suffices for the weak conjecture. The proof includes the cost of obtaining temporary spins from within the physical state.",
 "The first power of the logarithm also needs the earlier circuit constructions. This note tracks the costs of repeated choices as the temperature changes.",
 "The determinant method in the supplied draft gives a bound for all cut sizes. A path through the spins then gives an explicit, size-dependent circuit bound.",
 "The largest allowed probability of low-rank branches in an exact ensemble can be exponentially small in the cut length times the square of b.",
 "A separate pair-interaction example uses dimension 256. It allows local perturbations and gives the larger numerical exponent (2 minus the square root of 2) / 28."
]
for j,((key,file,title),body) in enumerate(zip(docs[35:],desc)):
    y=633-j*56
    chip(y-8,key,amber if key in ("E","L") else teal)
    text(98,y,title,10.4,ink,"Helvetica-Bold")
    checked(98,y-7,399,body,y-45,10.3,12.0)
    side_link(3,key,1,y)
    if j<9:line(98,y-42,556,y-42)
text(56,74,"The earlier project manuscript W on gate diameter is in the source archive under dependencies.",9.2,gray)
c.showPage()

header(4,"Temperature accounting")
heading(4,"Where the fourth power in I came from")
checked(56,674,500,"In the proof of I the first regular length <i>s</i> is exponential in 1 + <i>b</i>. Real-time errors of order exp(&#8722;<i>c s</i> log <i>s</i>) can then absorb the conditioning of the thermal comparisons. The proof no longer uses an opening of that radius.",608,11.7,15.4)
box(56,464,500,139,light)
text(71,580,"Three costs in the logarithm of the spacing",11.6,teal,"Helvetica-Bold")
rows=[
 ("Clearance per complete test","(1 + b) log s","R",2),
 ("Number of complete tests near an end","log s","R",7),
 ("Cost per unit of perimeter","1 + b","R",9)
]
for j,(label,value,key,num) in enumerate(rows):
    y=551-31*j
    text(71,y,label,10.7,ink)
    text(330,y,value,11.7,ink,"Times-Italic")
    side_link(4,key,num,y)
    if j<2:line(71,y-11,538,y-11)
text(56,434,"How CB improves this estimate",15.3,ink,"Times-Bold")
checked(56,420,498,"The three costs in I give the fourth power in the exponent. CB separates the accuracy of the sweep from that of the protected state. The first needs only inverse powers of 1 + <i>b</i> when there are polynomially many positions. A second stage then supplies the many gaps needed for the geometric construction.",341,11.55,15.2)
jump(4,"FO",3,56,330,"FO 3   Two sweep scales")
jump(4,"CB",4,290,330,"CB 4   Second stage")
line(56,311,556,311)
text(56,286,"Two other temperature scales",15.3,ink,"Times-Bold")
checked(56,273,496,"The mixed-spin construction pays exp(<i>b</i>) times a polynomial in 1 + <i>b</i> and <i>E</i> for the spacing of individual centers. It leaves a connected Gibbs state. The square-root dependence from the supplied area-law draft enters the logarithm of the rank across a cut. That estimate retains the length of the cut.",201,11.55,15.1)
jump(4,"P",10,56,189,"P 10   Sharp spacing")
jump(4,"H",1,224,189,"H 1   Remaining spins")
jump(4,"A",2,396,189,"A 2   Cut rank")
box(56,73,500,92,shade)
text(70,144,"Reproduction",10.6,blue,"Helvetica-Bold")
checked(70,132,467,"The source archive contains the manuscripts, the finite checks and their outputs, and the earlier project arguments used in I. The supplied area-law draft is cited separately. The calculations are for arbitrary classical mixtures and do not bound the work of sampling their labels.",78,11.1,14.2)
c.showPage()

header(5,"Removing the synthesis cost")
heading(5,"Which operations can now be replaced?")
checked(56,672,498,"The two-exponential depth bound in I still uses arbitrary gates on large regions. These three notes remove that cost for certain corrections and make the remaining finite-precision requirement explicit.",616,11.8,15.4)
items=[
 ("Y","Many overlapping errors","A positive decomposition on each site of a doubled system repairs local errors without a volume factor. It lets us drop the very small, arbitrary output corrections in the two positive expansions of I. The replacement operations have short block descriptions in both directions.",5,"Deletion of small changes"),
 ("J","The inverse of one chosen approximation","The proof pairs two sweeps of a high-order product formula. This provides an invertible finite approximation to the restricted thermal flow. Exact unitary blocks for the product and its own inverse have a scale bound independent of the approximation accuracy.",4,"Scale of paired sweeps"),
 ("F","One finite state","A sufficiently accurate ensemble for a full-rank density can be repaired using a product rotation and a phase of each known prepared vector. Each branch costs three uses of the given circuit or its inverse, plus polynomially many elementary gates on the original spins.",2,"Phase and classical weights")
]
for j,(key,title,body,page,linkname) in enumerate(items):
    y=589-j*128
    chip(y-8,key,teal)
    text(98,y,title,11.3,ink,"Helvetica-Bold")
    side_link(5,key,1,y)
    checked(98,y-12,441,body,y-82,11.1,14.2)
    jump(5,key,page,98,y-94,key+" "+str(page)+"   "+linkname)
    if j<2:line(98,y-108,556,y-108)
box(56,70,500,137,shade)
text(70,185,"What the next four notes address",11.2,amber,"Helvetica-Bold")
checked(70,171,464,"For a single exponential multiplying the logarithm, it would suffice to obtain the initial rays by circuits of polynomial depth in the patch size up to the local errors of Y. The next notes narrow this requirement to a source and a column of an operator. Page 9 of the guide discusses two ways to normalize a column and a larger range of accuracies.",94,11.2,14.3)
jump(5,"Y",6,70,86,"Y 6   Conditional bound")
jump(5,"F",3,308,86,"F 3   Finite-state threshold")
c.showPage()

header(6,"Finite circuit tasks")
heading(6,"The two remaining input requirements")
checked(56,672,498,"One needs to prepare certain joint source states, including the physical Gibbs state for smaller lattices. The other requirement is to implement an isometry on the relevant input, which can be entangled with its surroundings. Both are still open at the required cost.",610,11.65,15.2)
items=[
 ("DI","A conditional bound with a single exponential","A stronger estimate on the Gram matrix avoids a large two-copy exchange operation. Source states only need one sufficiently high precision. Section 7 also gives a version that tests an isometry on the actual input.",8,"Actual inputs"),
 ("Z","Erasures and weak corrections","Isolated mixed spins inside a plaquette can be used to clear a disk by swaps. They also allow a physical input to move into a temporary slot. The return through the comparison uses small operations with short inverse descriptions.",7,"Uniform mixed sites"),
 ("PS","An asymmetric polar decomposition","Resolvents can handle the polar part of a well-conditioned matrix times an exponential of a Hamiltonian. A related recursion requires access to logarithms of regularized Gram matrices at intermediate stages.",3,"Recursive version"),
 ("TC","Normalizing one column","For an ordinary disk a single rectangular isometry suffices. The square polar factor and the remaining comparisons have polynomial block descriptions. A corridor also needs access to the fields on its boundary intervals.",2,"Algebraic identity")
]
for j,(key,title,body,page,linkname) in enumerate(items):
    y=586-j*122
    chip(y-8,key,amber if j==0 else teal)
    text(98,y,title,11.2,ink,"Helvetica-Bold")
    side_link(6,key,1,y)
    checked(98,y-11,438,body,y-79,11.15,14.3)
    jump(6,key,page,98,y-90,key+" "+str(page)+"   "+linkname)
    if j<3:line(98,y-103,556,y-103)
box(56,68,500,39,shade)
checked(68,102,474,"These reductions do not establish a single-exponential temperature cost for elementary gates. The bound on guide page 1 still pays an additive cost for arbitrary synthesis.",71,10.9,13.2,amber)
c.showPage()

header(7,"Reduced Gibbs states")
heading(7,"When observed regions are exactly separable")
checked(56,670,495,"For a different application of the same Markov estimates, consider observing several small regions and tracing out the rest of the Gibbs state. The joint density can be exactly a positive sum of product densities even when classical correlations persist.",602,11.7,15.4)
box(56,467,500,135,light)
text(70,580,"Sufficient separation distances",11.4,teal,"Helvetica-Bold")
checked(70,566,466,"Write <i>A</i> for the total number of observed sites. For arbitrary sets a distance of order (1 + <i>b</i>)<super>2</super><i>A</i> is sufficient. For <i>k</i> regions of at most <i>a</i> sites and radius at most <i>a</i>, the following alternative estimates use the spacing of their centers.",507,11.3,14.1)
text(71,505,"Along a line",10.3,ink,"Helvetica-Bold")
text(71,481,"In the plane",10.3,ink,"Helvetica-Bold")
checked(177,516,355,"exp(<i>C</i>(1 + <i>b</i>)) times (<i>a</i> + 1)",493,11.6,14.4)
checked(177,492,372,"exp(<i>C</i>(1 + <i>b</i>)) times (<i>a</i> + 1 + ((<i>a</i> + 1) log(2 + <i>k</i>))<super>1/2</super>)",470,11.6,14.4)
chip(430,"XS",teal)
text(98,438,"A floor on each prepared density",11.3,ink,"Helvetica-Bold")
side_link(7,"XS",1,438)
checked(98,425,437,"Use a measurement on copies of the annulus around each region. An entropy variational problem gives a uniform lower bound on the local states in the decomposition. The residual error is small enough to absorb into the product of these lower bounds.",348,11.25,14.3)
jump(7,"XS",4,98,348,"XS 4   Local lower bound")
jump(7,"XS",6,300,348,"XS 6   Channel version")
line(98,329,556,329)
chip(292,"XR",teal)
text(98,300,"Handling many observations at once",11.3,ink,"Helvetica-Bold")
side_link(7,"XR",1,300)
checked(98,287,440,"First prove that a thermal comparison on one disk gives a measure-and-prepare channel to its small interior. Next expand the changes on overlapping disks and regroup terms with positive weights. The dimension of the joint exterior does not enter.",214,11.25,14.3)
jump(7,"XR",4,98,210,"XR 4   Local changes")
jump(7,"XR",6,300,210,"XR 6   Positive regrouping")
box(56,71,500,112,shade)
text(70,161,"Scope of this application",10.9,amber,"Helvetica-Bold")
checked(70,147,466,"A product decomposition of the reduced state does not specify how to prepare its correlations with the omitted spins. Also, a chain of observations with the stated spacing is different from two growing regions. The fixed-temperature depth example uses two regions whose volumes grow faster than their separation.",78,11.15,14.3)
c.showPage()

header(8,"The corner question")
heading(8,"One comparison for both weights")
checked(56,671,496,"Two preprints by Dave Goel study the preparation question in a model allowing extra systems to be discarded. Part I reduces the general case to an estimate for a pair of weights. Part III treats particular classes of weights and explains why applying a separate bound twice can fail.",604,11.6,15.1)
box(56,467,500,134,light)
text(70,580,"Proposed result from the local comparisons",11.3,teal,"Helvetica-Bold")
checked(70,566,462,"For a fixed local conjugation bound, choose a single separable operator before specifying any weight. The error after weighting is exponentially small in the corner separation relative to the mass of that same test. The estimate includes the average of the shielded weight and the penalty weight in Theorem 1.1(b) of Part I.",489,11.45,14.4)
jump(8,"JT",1,70,480,"JT 1   Simultaneous statement")
jump(8,"JT",2,328,480,"JT 2   Corner estimate")
text(56,436,"Why tracing out the middle helps",15.6,ink,"Times-Bold")
rows=[
 ("1","Limit the large corrections near close pairs","Delete corrections whose support might connect different observed sets. The local conjugation bound controls this error at the output. The cutoff is chosen by distance to the second-nearest observed set.",4),
 ("2","Resolve the remaining positive factors","Work backwards from an arbitrary positive test. A gate on untouched sites can be split into a scalar identity and a rare positive term. The disk and corridor comparisons permit the same type of split on traced regions.",6),
 ("3","Count paths of failures","Without a chain of failures between two sets, the contribution is separable across the observations. The bound for the remaining mass holds under every positive test on the truncated marginal.",8)
]
for j,(label,title,body,page) in enumerate(rows):
    y=405-j*84
    chip(y-9,label,teal)
    text(98,y,title,10.9,ink,"Helvetica-Bold")
    side_link(8,"JT",page,y)
    checked(98,y-9,425,body,y-70,11.05,13.9)
    if j<2:line(98,y-67,556,y-67)
box(56,69,500,98,shade)
text(70,146,"What the argument assumes",10.8,amber,"Helvetica-Bold")
checked(70,133,466,"The implication uses C and the disk and corridor comparisons of I or CB. Its local comparisons need independent review. No assumption on elementary gate synthesis enters. Returning all the omitted spins is a further step in the full preparation problem.",76,11.2,14.2)
c.showPage()

header(9,"New precision bounds")
heading(9,"Accuracy and the remaining exponential")
box(56,544,500,129,light)
text(70,650,"Precision range for the elementary depth estimates",11.4,teal,"Helvetica-Bold")
checked(70,635,471,"For a fixed power <i>p</i> independent of temperature, the proposed depth estimate on page 1 holds for",597,11.4,14.8)
checked(132,599,378,"<i>E</i> = log(2<i>L</i>/"+EPS+") at most <i>L</i><super>2</super> / [1 + log(2 + <i>L</i>)]<super>p</super>.",574,12.4,16)
checked(70,573,470,"This includes every fixed power of <i>L</i> strictly below two at sufficiently large size.",548,11.4,14.8)
items=[
 ("UA","Tracking the earlier two-region schedule","The precision threshold first retains an extra factor from the mesh. The proof makes explicit the cost of controlled operations, support growth, the fractions of clean sites and the repetitions of local tests.",4,"Local projections"),
 ("EC","A temperature-independent threshold","An exact subspace count supplies a fixed fraction of blank sites in the intermediate size range. This step uses the expensive synthesis already allowed in the double-exponential bound. Errors with E proportional to the area are still outside the theorem.",2,"Compression with sparse errors"),
 ("DT","Eliminating a random transfer","One reversible transfer gives a block of a pair of tests. A fixed-point search identity takes odd powers of its singular values. Opposite phases give the desired action on any prescribed finite list.",2,"Phase recursion"),
 ("BL","The conditional single-exponential objective","Two constructions use full-rank logarithms. One biases product projections and the other uses a local channel. The availability of their logarithms as efficient circuits, the corridor fields and the separate small-lattice input remain open.",5,"Local channel construction")
]
for j,(key,title,body,page,linkname) in enumerate(items):
    y=509-j*117
    chip(y-8,key,amber if j==3 else teal)
    text(98,y,title,11.25,ink,"Helvetica-Bold")
    side_link(9,key,1,y)
    checked(98,y-10,448,body,y-78,11.1,14.15)
    jump(9,key,page,98,y-87,key+" "+str(page)+"   "+linkname)
    if j<3:line(98,y-101,556,y-101)
c.showPage()

header(10,"Current proof")
heading(10,"The cubic temperature exponent")
checked(56,670,496,"CB supplies the earlier uniform width and depth bounds. It replaces the opening step in the earlier proof I. The two stages keep the same number of exponentials while reducing the power inside them from four to three.",608,11.8,15.5)
items=[
 ("CB","Two stages of openings","A ring of first-stage disks creates the ends of the strips needed for a second, more accurate comparison. Every dividing line reaches a designated gap. The last sections check the circuit requirements and the resulting time bounds.",4,"Crossings at the ends of a strip"),
 ("FO","A first disk with few positions","A pressure comparison with constant relative error suffices. One must still protect the purification of the overlap to much higher accuracy. A positive reserve on failure gives a new Hamiltonian confined to the trial neighborhood.",6,"Restoring a failed trial"),
 ("PB","Entropy through many strips in parallel","A strip may contain strong terms in its interior. An interaction picture treats its center. When one strip contributes a nonlocal error, another cut in just that strip leaves an ordinary region for the induction.",4,"Changing a single strip")
]
for j,(key,title,body,page,linkname) in enumerate(items):
    y=584-j*126
    chip(y-8,key,teal)
    text(98,y,title,11.2,ink,"Helvetica-Bold")
    side_link(10,key,1,y)
    checked(98,y-12,440,body,y-86,11.2,14.2)
    jump(10,key,page,98,y-95,key+" "+str(page)+"   "+linkname)
    if j<2:line(98,y-107,556,y-107)
box(56,68,500,142,shade)
text(70,186,"What to verify",11.2,amber,"Helvetica-Bold")
checked(70,171,469,"In PB, check the order of multiplication in the real-time norm estimate, especially the unitary inserted on the left of one strip. In FO, check that only the additive information cost can use lower accuracy. In CB, check all the ends of the second ring, including the effect of earlier failures. The last physical and elementary steps still use the earlier project arguments.",92,11.15,14.1)
jump(10,"LE",5,70,85,"LE 5   Next conditional estimate")
jump(10,"EC",1,305,85,"EC 1   Precision range")
c.showPage()

header(11,"The coefficient of the logarithm")
heading(11,"Paying for a large matrix less often")
box(56,548,500,124,light)
text(70,650,"What the argument changes",11.6,teal,"Helvetica-Bold")
checked(70,636,466,"A layer of arbitrary unitaries on the initial regions can be expensive. The old schedule pays that price repeatedly as the precision increases. PC first groups the repeated tests at a length <i>X</i> large enough for the finite library of gates. The resulting estimate is useful above a double-exponential threshold in a polynomial of the inverse temperature.",553,11.55,15.0)
items=[
 ("LT","Make the tests close to letter tests","A local series calculation removes successive orders by unitary rotations and invertible row operations. The truncated inverse used in the last row preserves its kernel exactly. The individual deviations are small in block scale.",6,"Exact row identity"),
 ("SC","Split a selected circuit into short pieces","A translated grid limits how many wires must be cut. Bell pairs join the pieces in a matrix element. Small spatial squares supply many different unitary descriptions in parallel. The coefficient of the selected term pays for the cuts.",4,"Supplying the matrix entries"),
 ("AT","Put the entire approximation on failure","A first contraction has the desired eigenspace at one. On its complement a power series suppresses the remaining eigenvalues. Every truncation of this series acts as identity on the target after the two failure factors are included.",5,"Failure correction"),
 ("PC","Pass from one square to the full lattice","A local loss estimate controls overlapping tests without multiplying the rejection error by the number of tiles. The resulting test replaces the first part of the earlier coherent schedule. The whole argument still depends on that schedule.",3,"Overlapping sublists")
]
for j,(key,title,body,page,linkname) in enumerate(items):
    y=515-j*117
    chip(y-8,key,teal)
    text(98,y,title,11.25,ink,"Helvetica-Bold")
    side_link(11,key,1,y)
    checked(98,y-10,448,body,y-78,11.1,14.15)
    jump(11,key,page,98,y-87,key+" "+str(page)+"   "+linkname)
    if j<3:line(98,y-101,556,y-101)
jump(11,"BC",1,56,63,"BC 1   A product ensemble with logarithmic local biases")
c.showPage()

header(12,"The coefficient in block diameter")
heading(12,"Separating temperature and width")
box(56,556,500,116,light)
text(70,651,"What the new estimate assumes",11.4,teal,"Helvetica-Bold")
checked(70,635,467,"The first improvement AW needs the earlier positive resolution and the ordered thermal comparison for general interactions. It uses the global Markov bound on the full state. Arbitrary block unitaries are allowed. At every accuracy three layers on the physical spins suffice under those inputs.",563,11.5,15)
items=[
 ("MR","Put some mixing back at each site","Start from two descriptions of the same density. A small amount of product noise in each branch can be compensated exactly using the other description.",1,"Mixed input resolution"),
 ("ST","Stop a term as soon as its support is small","Eliminate one inner site at a time in a partial trace. At the first crossings of concentric squares, only a limited number of radii can be charged to each small event.",4,"Radial count"),
 ("RL","Keep the label of each local purification","An exact positive change of weights keeps a product distribution available on the next square. The remaining Gram error gives an invertible gate exponentially close to identity.",3,"Positive reweighting"),
 ("CS","Fit the construction on the physical spins","Use a smoothed recovery map on each triangle. The relevant rank is the Schmidt rank required for each intermediate state on the cut. A polar extension controls leakage.",3,"Recovery with a wide collar"),
 ("AW","Three layers for the original Gibbs state","The enlarged preparation has a uniform spatial decay rate after the first large length. A separate small-support expansion bounds the Schmidt ranks on each triangle.",7,"Combining the estimates")
]
for j,(key,title,body,page,linkname) in enumerate(items):
    y=528-j*96
    chip(y-8,key,teal)
    text(98,y,title,11.1,ink,"Helvetica-Bold")
    side_link(12,key,1,y)
    checked(98,y-10,448,body,y-63,11.15,14.25)
    jump(12,key,page,98,y-71,key+" "+str(page)+"   "+linkname)
    if j<4:line(98,y-82,556,y-82)
c.showPage()

header(13,"Width and depth")
heading(13,"Two fixed-temperature targets")
checked(56,670,493,"All estimates use mixtures of product inputs followed by unitary circuits on the original spins. Fix <i>b</i> = "+BETA+"<i>J</i> and let <i>E</i> = log(2<i>L</i>/"+EPS+"). The first two rows count arbitrary gates with the displayed diameter. The last row uses elementary gates.",609,11.6,15)
box(56,426,500,160,light)
text(70,566,"MODEL",9,teal,"Helvetica-Bold")
text(241,566,"WIDTH",9,teal,"Helvetica-Bold")
text(385,566,"DEPTH",9,teal,"Helvetica-Bold")
line(70,556,542,556)
for j,(name,wid,dep) in enumerate([
    ("Three unitary layers","<i>W</i> + <i>C E</i>/log(2+<i>E</i>)","3"),
    ("Fixed width for each b","<i>W</i>","<i>C</i>(1 + <i>P E</i>/<i>W</i>)"),
    ("Nearest neighbors","1","<i>P E</i> + exp(<i>W</i>)")]):
    y=535-j*30
    text(70,y,name,10.5,ink,"Helvetica-Bold")
    checked(241,y+11,134,wid,y-9,12.05,14)
    checked(385,y+11,155,dep,y-9,12.05,14)
checked(70,456,469,"<i>W</i> = exp(<i>C</i>(1+<i>b</i>)<super>3</super>), &nbsp; <i>P</i> = poly(1 + <i>b</i>). All constants are independent of <i>L</i> and "+EPS+".",431,11.6,15)
jump(13,"TR",1,56,400,"TR 1   Both depth estimates")
jump(13,"SI",1,305,400,"SI 1   All accuracies for width")
text(56,361,"How the second row works",15.6,ink,"Times-Bold")
checked(56,348,499,"TR uses the physical scale step at a length depending on temperature alone. Every later weak change is small enough for the spatial rate in the kernel tests to stay bounded below. Group consecutive operations within the diameter budget <i>W</i>. The total of the layer diameters is at most a constant times <i>W</i> + <i>P E</i>.",269,11.65,15.3)
jump(13,"FW",2,56,256,"FW 2   Grouping successive layers")
jump(13,"TR",5,304,256,"TR 5   Synchronizing the layers")
text(56,214,"What remains open",15.6,ink,"Times-Bold")
checked(56,202,498,"The middle row allows larger gates at lower temperature. An elementary circuit with the same single-exponential uniform temperature cost would also need to handle finite sources and the coherent return of the interior of each region. The second and third rows use the precision range on guide page 9. They assume the earlier coherent schedules.",113,11.55,15.1)
jump(13,"DI",1,56,86,"DI 1   Finite synthesis tasks")
jump(13,"CT",1,304,86,"CT 1   The elementary test")
c.showPage()

header(14,"Physical scale step")
heading(14,"Why the step can be repeated")
checked(56,672,495,"Use PL and SI for the current width estimate. The ingredients on guide page 12 give the first version on enlarged sites. A second argument keeps all registers on the original spins, so a new input can be supplied at every scale.",612,11.6,15)
items=[
 ("PL","Fit the labels into the physical input","At a large length there are enough mixed positions to represent a short list of labels by nearly orthogonal vectors. Test the entire incoming subspace, including an arbitrary reference. A small Gram error becomes an exact weak factor.",6,"Simultaneous comparison"),
 ("SI","Use one fresh mixed input per tile","Keep a mixture on the tile after each round. Its spectral bound supplies at least one maximally mixed spin before the next round. Only the last step drops the residual gates. This yields the width on guide page 13.",5,"Restoring the invariant"),
 ("TR","Stop the iteration for the depth estimates","The short physical layers set a uniform spatial rate. Arbitrary block gates use a local projection at their base. Nearest-neighbor gates require the larger test length of CT. Both schedules have polynomial temperature cost per accuracy logarithm.",7,"The higher precision range"),
 ("CT","Limit work and time on the full square","One Fourier register replaces a list of coefficient choices. The growing computation takes place in smaller regions. Only a bounded number of transfers cross the entire square. This refines the sparse execution and failure test on guide page 11.",4,"Distributing the program")
]
for j,(key,title,body,page,linkname) in enumerate(items):
    y=585-j*115
    chip(y-8,key,teal)
    text(98,y,title,11.1,ink,"Helvetica-Bold")
    side_link(14,key,1,y)
    checked(98,y-10,448,body,y-79,11.1,14.25)
    jump(14,key,page,98,y-87,key+" "+str(page)+"   "+linkname)
    if j<3:line(98,y-101,556,y-101)
box(56,65,500,78,shade)
checked(70,132,464,"SI 6 compares the three-layer width with the earlier fixed-temperature witness. The match is conditional on that witness and the stated upper-bound inputs. The separate raw cost of elementary synthesis on small systems remains open.",73,11.1,14.4)
c.showPage()
c.save()
guide=PdfReader(BytesIO(buf.getvalue()))
writer=PdfWriter()
writer.add_metadata({"/Title":"The temperature dependence of Gibbs circuit depth","/Subject":"Two-dimensional spin systems, exponential lower bound and conditional upper estimates"})
for pg in guide.pages:writer.add_page(pg)
writer.add_outline_item("Guide and current status",0,bold=True)
writer.add_outline_item("Proof of the new upper bound",1)
writer.add_outline_item("Lower bounds and supporting estimates",2)
writer.add_outline_item("Temperature accounting and missing estimates",3)
writer.add_outline_item("Removing the synthesis cost",4)
writer.add_outline_item("Two finite circuit tasks",5)
writer.add_outline_item("Exact separation of observed regions",6)
writer.add_outline_item("Joint corner tests and the two preprints",7)
writer.add_outline_item("Finite columns and higher precision",8)
writer.add_outline_item("The cubic temperature exponent",9)
writer.add_outline_item("A smaller coefficient of the logarithm",10)
writer.add_outline_item("An additive temperature cost for width",11)
writer.add_outline_item("Two fixed-temperature targets",12)
writer.add_outline_item("How to use the physical scale step",13)
writer.set_page_label(0,13,PageLabelStyle.DECIMAL,prefix="Guide ",start=1)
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
