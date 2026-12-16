"""Validate the table entries, destinations and typesetting of the two PDFs."""
from pathlib import Path
import pymupdf as pdf

HERE = Path(__file__).resolve().parent
expected = [
    ["loop"]*3, ["loop"]*3, ["mix"]*3, ["gap"]*3,
    ["planar", "conj1", "localrapid"], ["planar", "conj1", "conj2"],
    ["stable"]*3, ["cutproof"]*3, ["pressure","loopmodel","loopmodel"],
    ["analytic"]*3, ["analytic","conj3","conj3"], ["planarwire"]*3,
] + [["inherit","sheetmodel"] for _ in range(5)] + [["endfields","sheetmodel"]]
OPEN,NEG="conj",{"loopmodel","sheetmodel","planarwire","endfields"}
# Positive and negative cells still awaiting full formal verification, zero-based.
proposed={25,26,33,34,35,46}
def mark(name,i):
    if i in proposed:
        return "−" if name in NEG else "+"
    if name.startswith(OPEN):
        return 'Open '+name[-1]
    return '×' if name in NEG else '✓'

def index_links(doc):
    targets="exchange plane complex tools sheet gauge wire inheritance sampler recovery equilibrium planargap grid correct factor entropy gradient lift transport elementary finitevelocity vflat direct upgrade closure calculus".split()
    starts=[7,10,14,20,22,23,25,33,37,42,46,49,53,56,60,63,66,69,72,76,81,84,87,88,92,101,len(doc)]
    page=doc[-1]
    entries=[link for link in page.get_links() if link.get("nameddest") in targets]
    assert len(entries)==3*len(targets)
    heads=[h for h in doc.get_toc() if h[0]==2]
    assert len(heads)==len(targets)
    for i,dest in enumerate(targets):
        rows=entries[3*i:3*i+3]
        first,last=starts[i],starts[i+1]-1
        letter=chr(ord("A")+i)
        span=str(first) if first==last else f"{first}–{last}"
        assert all(x["page"]+1==first and x["nameddest"]==dest for x in rows)
        assert page.get_textbox(rows[0]["from"]+(-2,-2,2,2)).strip()==letter
        assert page.get_textbox(rows[2]["from"]+(-2,-2,2,2)).strip()==span
        assert heads[i][2]==first and heads[i][1].startswith(letter+" ")
    print("All 26 entries in the proof index agree with the appendix bookmarks and page ranges.")

def verify(name):
    file = HERE / (name+".pdf")
    log = (HERE/(name+".log")).read_text(errors='replace')
    for flag in ['Overfull','undefined references','Undefined control sequence',
                 'multiply defined','multiply-defined','Missing character']:
        assert flag not in log, (name,flag)
    with pdf.open(file) as doc:
        p=doc[0]
        links=p.get_links()
        b=next(i for i,x in enumerate(links) if x.get('nameddest')=='loop')
        cells=links[b:b+48]
        names=[x['nameddest'] for x in cells]
        assert names==sum(expected,[]), (name, names)
        for k,x in enumerate(cells):
            rect=x['from']
            area=(rect.x0-2,rect.y0-2,rect.x1+2,rect.y1+2)
            t=p.get_textbox(area)
            assert mark(x['nameddest'],k) in t,(k,t,x)
        assert [mark(x,i)[0] for i,x in enumerate(names)].count("O")==5
        symbols=[mark(x,i) for i,x in enumerate(names)]
        assert [symbols.count(s) for s in ('✓','×','+','−')]==[31,6,0,6]
        n=0
        for page in doc:
            raw=page.get_text()
            assert '??' not in raw and '�' not in raw
            assert len(raw)>1100, (page.number,len(raw))
            for x in page.get_links():
                if x['kind']==pdf.LINK_URI:
                    assert x["uri"].startswith("https://")
                else:
                    assert 0<=x['page']<len(doc), x
                n+=1
            for x0,y0,x1,y1,*_ in page.get_text("words"):
                assert x0>35 and x1<page.rect.width-35, (page.number,x0,x1)
                assert 25<y0<=y1<page.rect.height-24
                if y0<775:
                    assert y1<790,(page.number,y1)
        assert len(doc)==(6 if name=='tables' else 105),len(doc)
        toc=doc.get_toc()
        assert all(1<=x[2]<=len(doc) for x in toc)
        if name=="full":
            index_links(doc)
        warnings=pdf.TOOLS.mupdf_warnings()
        assert not warnings, warnings
        print(f"{name}: {len(doc)} pages, {n} links, {len(toc)} bookmarks, 48 table marks checked.")
if __name__=='__main__':
    for name in ('tables','full'):
        verify(name)
    with pdf.open(HERE/"tables.pdf") as guide, pdf.open(HERE/"full.pdf") as proof:
        for i in range(1,6):
            assert guide[i].get_text()==proof[i].get_text(), i+1
        assert guide[0].get_text().split("Select a mark")[0]==proof[0].get_text().split("Select a mark")[0]
        print("The six guide pages match in both editions, apart from the page-one navigation line.")
