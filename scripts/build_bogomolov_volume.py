"""Assemble the reviewed PDFs and the Chinese reading guide. No network access.
If the guide isn't compiled, this uses XeLaTeX from PATH, with shell escape off.
The expected page counts and cross-reference destinations are checked on output.
"""
import argparse
from pathlib import Path
from collections import Counter
import subprocess
from build import build
import pymupdf as pm

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'papers'
TEMP=ROOT/'build'
GUIDE='guide'
PAPERS=[
    ('A','单环面方向的完整障碍界','one-torus-obstruction',11),
    ('B','投影方程与任意秩下界','projected-equations',10),
    ('C','调整权重与恢复角尺度','extension-weights',12),
    ('D','半阿贝尔簇的小点与挠点计数','semiabelian-small-points',7),
    ('E','阿贝尔簇的相对热流与余维常数','codimension-gap',11),
    ('F','分裂混合乘积与角方向热估计','mixed-obstruction',16),
    ('G','半阿贝尔簇的除子间隙','semiabelian-divisors',12),
    ('H','显式插值与小点闭包','explicit-small-points',7)]
TITLES=['研究范围与两项限制','八篇稿件与证明依赖','如何保住原来的次数比','高秩的已得范围与缺口','审核与机器检查']
FILENAME='bogomolov-extensions.pdf'
TOTAL = 5 + sum(entry[-1] for entry in PAPERS)

def test(ok,why):
    if not ok: raise RuntimeError(why)

def typeset(name):
    work=TEMP/name
    work.mkdir(parents=True,exist_ok=True)
    cli=['xelatex','-no-shell-escape',
         '-halt-on-error','-interaction=nonstopmode','-file-line-error',
         '-output-directory='+work.relative_to(ROOT).as_posix(),'extensions/'+name+'.tex']
    for _ in range(2):
        r=subprocess.run(cli,cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        test(r.returncode==0,r.stdout[-1600:].decode('utf-8','replace'))
    log=(work/(name+'.log')).read_text(encoding='utf8',errors='ignore')
    for word in ['Missing character:','Overfull','undefined references','LaTeX Warning:']:
        test(word not in log,name+': '+word)
    return work/(name+'.pdf')

def goto(page,rect,dest):
    page.insert_link({'kind':pm.LINK_GOTO,'from':pm.Rect(rect),'page':dest,
                      'to':pm.Point(0,0),'zoom':0})

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--recompile',action='store_true',
                        help='recreate all source PDFs as well as the combined volume')
    args=parser.parse_args()
    (TEMP/GUIDE).mkdir(parents=True,exist_ok=True)
    front=TEMP/GUIDE/(GUIDE+'.pdf')
    if args.recompile or not front.exists() or front.stat().st_mtime < (ROOT/'extensions'/(GUIDE+'.tex')).stat().st_mtime:
        front=typeset(GUIDE)
    OUT.mkdir(exist_ok=True)
    book=pm.open()
    with pm.open(front) as doc:
        test(len(doc)==5 and '阿贝尔簇' in doc[0].get_text(),'guide layout')
        book.insert_pdf(doc,links=False)
    toc=[[1,t,i+1] for i,t in enumerate(TITLES)]
    offsets={}
    targets=[]
    for mark,title,stem,expected in PAPERS:
        path=OUT/(stem+'.pdf')
        if args.recompile or not path.exists():
            build(stem)
        test(path.stat().st_mtime >= (ROOT/'tex'/(stem+'.tex')).stat().st_mtime or
             abs(path.stat().st_mtime-(ROOT/'tex'/(stem+'.tex')).stat().st_mtime)<5,
             'stale source PDF: '+stem)
        with pm.open(path) as doc:
            test(len(doc)==expected,'page count drift for '+stem)
            offset=len(book)
            offsets[mark]=offset
            toc.append([1,mark+'   '+title,offset+1])
            for depth,sub,p in doc.get_toc():
                test(1<=p<=len(doc),'outline')
                toc.append([1+depth,sub,offset+p])
            for i,pg in enumerate(doc):
                test('??' not in pg.get_text() and len(pg.get_text())>260,'unresolved content')
                for link in pg.get_links():
                    rec={'from':link['from']}
                    if link.get('uri'):
                        test(link['uri'].startswith('https://'),'unexpected URL')
                        rec.update(kind=pm.LINK_URI,uri=link['uri'])
                    else:
                        test(0<=link['page']<len(doc),'internal citation')
                        # Resolve article-local names now, so theorem.1 in each file stays distinct.
                        rec.update(kind=pm.LINK_GOTO,page=offset+link['page'],
                                   to=link.get('to',pm.Point(0,0)),zoom=0)
                    targets.append((i+offset,rec))
            book.insert_pdf(doc,links=False)
    test(len(book)==TOTAL,'overall pagination')
    for i,rec in targets:book[i].insert_link(rec)
    guide=book[1]
    for mark,dest in offsets.items():
        match=[w for w in guide.get_text('words') if 60<w[0]<70 and w[4]==mark]
        test(len(match)==1,'index marker '+mark)
        y=(match[0][1]+match[0][3])/2
        goto(guide,(60,y-20,536,y+20),dest)
    for i in (0,2,3,4):
        goto(book[i],(60,790,539,825),1)
    for mark,title,stem,n in PAPERS:
        offset=offsets[mark]
        for j in range(n):
            # Keep each article's printed area identical to its individual PDF.
            goto(book[offset+j], (28,776,160,831),1)
    book.set_toc(toc,collapse=1)
    book.set_metadata({'title':'从阿贝尔簇到半阿贝尔簇 · 有效 Bogomolov 下界',
        'subject':'第二轮研究与审核。八篇候选证明，待独立审稿。','creator':'XeLaTeX, pdfLaTeX, PyMuPDF'})
    final=ROOT/'extensions'/FILENAME
    book.save(final,garbage=4,deflate=True)
    book.close()
    links=Counter()
    with pm.open(final) as check:
        test(len(check)==TOTAL and len(check.get_toc())==len(toc),'output structure')
        for i,pg in enumerate(check):
            for a in pg.get_links():
                if a['kind']==pm.LINK_GOTO:
                    test(0<=a['page']<TOTAL,'dead destination')
                    links["local"]+=1
                elif a['kind']==pm.LINK_URI:links["external"]+=1
                else: raise ValueError(a)
            dest=[a.get('page') for a in pg.get_links()]
            if i==1:test(set(offsets.values())==set(dest),'article targets')
            else:test(1 in dest,'return link')
            # Render every page to catch damaged content streams.
            pg.get_pixmap(matrix=pm.Matrix(.42,.42),alpha=False)
        for i,rec in targets:
            links_i=check[i].get_links()
            test(any(abs(link['from'].x0-rec['from'].x0)<.01 and
                 link.get('page')==rec.get('page') and link.get('uri')==rec.get('uri')
                 for link in links_i),'link altered')
        test(sum(links.values())==len(targets)+len(PAPERS)+TOTAL-1,'lost links')
        # Annotations must not change even one raster pixel of an article.
        for mark, title, stem, page_count in PAPERS:
            with pm.open(OUT / (stem + '.pdf')) as source:
                for i in range(page_count):
                    left = source[i].get_pixmap(alpha=False)
                    right = check[offsets[mark]+i].get_pixmap(alpha=False)
                    test(left.digest == right.digest, 'article rendering changed: '+stem)
    print(final.name, TOTAL, 'pages,',len(toc),'bookmarks,',dict(links))

if __name__=='__main__':
    main()
