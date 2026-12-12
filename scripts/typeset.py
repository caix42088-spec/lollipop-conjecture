"""Typeset the local Markdown research manuscript with KaTeX and Chromium.
ReportLab draws the example network, running rules and folios.
Use a local web browser only. Network requests are blocked.
"""
import argparse
from html import escape
from io import BytesIO
from pathlib import Path
import json
import math
import os
import re
from itertools import combinations
from reportlab.graphics import renderSVG
from reportlab.graphics.shapes import Drawing,Line,Circle
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas
from pypdf import PdfReader,PdfWriter
from playwright.sync_api import sync_playwright

ROOT=Path(__file__).resolve().parents[1]
WORK=ROOT/'tmp'/'pdfs'
OUT=ROOT/'output'/'pdf'
KATEX=ROOT/'.work'/'math'/'node_modules'/'katex'/'dist'
DOCS={'zh':('证明稿.md','棒棒糖图猜想_计算机辅助证明','随机游走击中时间指数的极值图'),
      'en':('manuscript.md','Lollipop_HT_index','Extremal graphs for the hitting time index')}
MM=72/25.4

def illustration():
    d=Drawing(340,87)
    c1=HexColor('#174460')
    c2=HexColor('#9f4822')
    c3=HexColor('#7892a4')
    xy=[(51+38*math.cos(t*math.pi/3),43.5+38*math.sin(t*math.pi/3)) for t in range(6)]
    xy+=[(89+47*j,43.5) for j in range(1,6)]
    for i,j in combinations(range(6),2):
        d.add(Line(*xy[i],*xy[j],strokeColor=c3,strokeWidth=0.95))
    d.add(Line(*xy[0],*xy[10],strokeColor=c2,strokeWidth=1.8))
    for i,p in enumerate(xy):
        d.add(Circle(*p,4.3,fillColor=c2 if i>=6 else c1,strokeColor=HexColor('#ffffff'),strokeWidth=.65))
    svg=renderSVG.drawToString(d)
    return '<svg'+svg.split('<svg',1)[1]

def inline(line):
    pat=r"(\$[^$\n]*\$|\[[^\]]+\]\([^)]*\)|\*\*[^*]+\*\*|(?:proof|scripts|lean|supplement)/[A-Za-z_0-9.-]+\b|README\.md)"
    buf=[]
    for i,token in enumerate(re.split(pat,line)):
        if i%2==0:
            buf.append(escape(token))
        elif token.startswith('$'):
            buf.append('<span class="im">'+escape(token[1:-1])+'</span>')
        elif token.startswith('**'):
            buf.append('<strong>'+inline(token[2:-2])+'</strong>')
        elif token.startswith('['):
            title,url=token[1:-1].split('](',1)
            buf.append(f'<a href="{escape(url,quote=True)}">'+inline(title)+'</a>')
        else:
            buf.append('<code>'+escape(token)+'</code>')
    return ''.join(buf)

def section(tag,kind,html):
    return f'<{tag} class="unit {kind}" data-kind="{kind}">{html}</{tag}>'

def parse(text,lang):
    lines=[l.strip() for l in text.splitlines()]
    fig='图 1　$L(11,6)$。左侧为 6 个点的完全图，右侧为 5 条桥。' if lang=='zh' else (
        'Figure 1. $L(11,6)$ has a six-vertex clique and a path of five bridges.')
    parts=[]
    seenfig=False
    j=0
    while j<len(lines):
        s=lines[j]
        j+=1
        if not s: continue
        if s=='$$':
            expr=[]
            while lines[j]!='$$':
                expr.append(lines[j])
                j+=1
            j+=1
            expr='\n'.join(expr)
            label=re.findall(r'\\tag\{(.*?)\}',expr)
            expr=re.sub(r'\\tag\{(.*?)\}','',expr).strip()
            tag=f'<span class="eqno">({label[0]})</span>' if label else ''
            parts.append(section('div','math','<div class="dm">'+escape(expr)+'</div>'+tag))
        elif s.startswith('|'):
            rows=[]
            while True:
                cols=s.strip('|').split('|')
                if not all(re.fullmatch('[-: ]+',c) for c in cols):
                    tag='th' if not rows else 'td'
                    rows.append('<tr>'+''.join(f'<{tag}>'+inline(c.strip())+f'</{tag}>' for c in cols)+'</tr>')
                if j==len(lines) or not lines[j].startswith('|'):break
                s=lines[j]
                j+=1
            parts.append(section('div','tab','<table>'+''.join(rows)+'</table>'))
        elif s.startswith('#'):
            k=s.count('#',0,3)
            title=s.lstrip('# ').strip()
            parts.append(section(f'h{k}',f'h{k}',inline(title)))
        elif s.startswith('- ') or re.match(r'\d+\.\s',s):
            marker='•' if s.startswith('- ') else s.split(' ',1)[0]
            parts.append(section('div','item','<div class="bullet">'+marker+'</div><div>'+inline(s.split(' ',1)[1])+'</div>'))
        else:
            kind='p'
            if len(parts)==1:kind='subtitle'
            elif len(parts)==2:kind='date'
            elif len(parts)==3:kind='abstract'
            elif re.match(r'^\*\*(定理|引理|Theorem|Lemma)',s):kind='claim'
            parts.append(section('p',kind,inline(s)))
            if not seenfig and ('L(n,p)' in s or 'L(n, p)' in s) and kind=='p':
                parts.append(section('figure','fig',illustration()+'<figcaption>'+inline(fig)+'</figcaption>'))
                seenfig=True
    return '\n'.join(parts)

CSS="""
*{box-sizing:border-box}
@page{size:A4;margin:0}
body{margin:0;color:#19242c;background:white;font-size:10.6pt;line-height:1.78;
     font-family:'Times New Roman','Noto Serif SC','SimSun',serif;font-synthesis:none}
article,section{width:166mm;margin:auto}
section{height:296.8mm;position:relative;break-after:page;padding-top:20.4mm;overflow:visible}
section:last-child{break-after:auto}
.unit{margin:0;overflow:visible}
.p,.claim,.item,.abstract{padding:0.65mm 0;text-align:justify;line-break:strict;overflow-wrap:break-word}
code{font:normal 0.875em 'Consolas',monospace;color:#0e465a}
strong,h1,h2,h3,.subtitle,.date,figcaption,.bullet,th{font-family:'Noto Sans SC','Microsoft YaHei',sans-serif}
h1,h2,h3,strong{font-weight:650}
h1{font-size:22pt;line-height:1.3;padding:2mm 0 1mm;color:#183c50;letter-spacing:.03em}
h2{font-size:14pt;line-height:1.45;padding:3.1mm 0 1.4mm;color:#133f55}
h3{font-size:11.3pt;line-height:1.5;padding:2.25mm 0 1mm;color:#184157}
section>.unit:first-child:is(h2,h3){padding-top:0}
strong{color:#15394a}
a{color:#0d5976;text-decoration:none;border-bottom:.18mm solid #9abec9}
.subtitle{color:#85502e;font-size:12.4pt;line-height:1.6}
.subtitle strong{font-weight:500;color:inherit}
.date{font-size:9.1pt;color:#526670;padding:0.3mm 0 3.5mm}
.abstract{border-top:.44mm solid #264d64;border-bottom:.19mm solid #7f929d;padding:2mm .6mm;font-size:10.25pt}
.fig{text-align:center;padding:1mm 0 1mm}
.fig svg{width:90mm;height:auto;display:block;margin:auto}
figcaption{font-size:9pt;line-height:1.65;color:#485e6a}
.math{display:flex;position:relative;align-items:center;justify-content:center;
  padding:1.6mm 0;line-height:1.28;font-size:10.6pt}
.eqno{position:absolute;right:.1mm;line-height:1;font-size:10.2pt}
.dm{display:inline-block;white-space:nowrap}
.katex{font-size:1.09em}
.dm .katex{font-size:1.145em}
.im{display:inline;white-space:normal}
.im .katex .base{white-space:nowrap}
.katex-display{margin:0}
.item{display:grid;grid-template-columns:5.7mm auto}
.bullet{font-weight:550;color:#985332;text-align:center}
.tab{padding:2mm 0}
table{border-collapse:collapse;width:100%;font-size:9.6pt;line-height:1.48;font-variant-numeric:tabular-nums}
th,td{text-align:left;border-bottom:.15mm solid #c4cfd4;padding:1.06mm 1.3mm}
th{font-size:9pt;font-weight:550;color:#113e50;border-top:.4mm solid #18475b;border-bottom:.23mm solid #688793}
tr:last-child td{border-bottom:.35mm solid #18475b}
td:last-child,th:last-child{text-align:right}
html[lang=en] body{line-height:1.47;font-size:11.3pt}
html[lang=en] :is(h1,h2,h3,strong,.subtitle,.date,figcaption,.bullet,th){
    font-family:'Times New Roman','Liberation Serif',serif;letter-spacing:0}
html[lang=en] h1{font-size:23pt}
html[lang=en] .abstract{font-size:10.7pt}
html[lang=en] .dm .katex{font-size:1.16em}
html[lang=en] .item,html[lang=en] .p,html[lang=en] .claim{padding:.82mm 0}
html[lang=en] .im .katex{font-size:1.035em}
"""

LAYOUT=r"""async () => {
 const math=[...document.querySelectorAll('.im,.dm')];
 for (const el of math){
  let expr=el.textContent;
  try {
    katex.render(expr,el,{throwOnError:true,displayMode:el.className==='dm',strict:'ignore',output:'html'});
    // Keep the punctuation with the final inline math group even if
    // a longer formula breaks at a preceding relation.
    if(el.className==='im' && el.nextSibling?.nodeType===Node.TEXT_NODE) {
      const rest=el.nextSibling, tail=el.querySelector('.katex-html')?.lastElementChild;
      const stop=rest.data.match(/^[，。、：！？）.,!?)]/u);
      if(stop && tail?.classList.contains('base')){
        const mark=document.createElement('span');
        mark.textContent=stop[0];
        mark.style.font="normal 0.95em 'Times New Roman','Noto Serif SC','SimSun',serif";
        tail.appendChild(mark);
        rest.deleteData(0,1);
      }
    }
  } catch(e){throw new Error(expr+': '+e);}
 }
 await document.fonts.ready;
 const b=document.querySelector('article');
 const units=Array.from(b.children);
 const W=b.offsetWidth, S=96/25.4, H=255*S, reduced=[];
 for (const [ix,el] of units.entries()){
  el.dataset.idx=ix;
  if(el.dataset.kind==='math'){
    const eq=el.children[0], max=W-(el.children.length>1?59:3);
    const f=eq.getBoundingClientRect().width;
    if(f>max) {
      reduced.push([ix,Math.round(100*max/f)]);
      eq.style.fontSize=(max/f*.992)+'em';
    }
  }
 }
 const dims=units.map((el,i)=>({h:el.getBoundingClientRect().height,
   k:el.dataset.kind,t:el.innerText.slice(0,46)}));
 const n=units.length, cost=[0], parent=[-1];
 const heading=k=>k==='h2'||k==='h3';
 const appendix=dims.findIndex(e=>e.k==='h2' && /^(附录|Appendix)/.test(e.t));
 for(let j=1;j<=n;j++){
  let ht=0, best=Infinity, cut=-1;
  for(let i=j-1;i>=0;i--){
    if(appendix>=0 && j>appendix && i<appendix) break;
    ht+=dims[i].h;
    if(ht>H)break;
    if(i && (i<5 || heading(dims[i-1].k)))continue;
    let bad=i>0 && dims[i].k==='math'?62:0;
    if(i>0 && dims[i].k==='tab')bad+=94;
    if(i>0 && dims[i].k==='fig')bad+=105;
    if(i>0 && dims[i-1].k==='claim')bad+=40;
    if(i>0 && dims[i-1].k==='math' && /^(其中|这里|因此|又 |故|第二|这给|where|and |with |so |Here )/.test(dims[i].t))bad+=10;
    if(i>0 && dims[i-1].k==='item' && dims[i].k==='item')bad+=5;
    if(i>0 && heading(dims[i].k))bad-=8;
    if(i>0 && dims[i-1].k==='h3')bad+=100;
    if(i>0 && (dims[i-1].t.match(/(?:下式|如下|以下三项|该不等式|步骤|得到|故有|得|then|satisfies|gives|obtain|by|write|put|set|is|have|to|yield|where|hence)$/i)))bad+=35;
    if(i===0 && j<6)bad+=500;
    let slack=(H-ht)/H;
    let val=cost[i]+bad+72+(j===n?1050:1250)*slack*slack;
    if(j===n && ht<H*.27)val+=80;
    if(val<best){best=val;cut=i}
  }
  cost.push(best);parent.push(cut);
 }
 let path=[];
 for(let i=n;i>0;){
  if(parent[i]<0)throw new Error('cannot fit: '+i);
  path.unshift([parent[i],i]);i=parent[i]
 }
 const pages=[];
 for(let [i,j] of path){
   const p=document.createElement('section');
   document.body.appendChild(p);
   for(let ix=i;ix<j;ix++)p.appendChild(units[ix]);
   let start=p.getBoundingClientRect().top;
   let bot=p.lastElementChild.getBoundingClientRect().bottom-start;
   pages.push({i,j,first:dims[i].t,last:dims[j-1].t,
      bottom: Math.round(bot/S*10)/10,
      headings:[...p.querySelectorAll('h2')].map(e=>e.innerText),
      overflow:[...p.children].filter(e=>e.scrollWidth>W+3).map(e=>e.dataset.idx)});
 }
 b.remove();
 return {pages,reduced,dims};
}"""

def merge_pdf(pdf,report,lang,path):
    base=PdfReader(BytesIO(pdf))
    writer=PdfWriter()
    if len(base.pages)!=len(report['pages']):raise RuntimeError("page count mismatch")
    for ix,page in enumerate(base.pages):
        w,h=map(float,(page.mediabox.width,page.mediabox.height))
        buf=BytesIO()
        c=canvas.Canvas(buf,pagesize=(w,h),invariant=True)
        c.setStrokeColor(HexColor('#9eafb7'))
        c.setLineWidth(.43)
        left,right=22*MM,w-22*MM
        c.setFillColor(HexColor('#3b5968'))
        c.setFont('Helvetica',8.1)
        if ix:
            c.drawString(left,h-13.7*MM,'RANDOM WALKS     /     HITTING TIME INDEX')
            c.drawRightString(right,h-13.7*MM,'12 DEC 2026')
            c.line(left,h-16*MM,right,h-16*MM)
        c.line(left,16.1*MM,right,16.1*MM)
        c.setFont('Helvetica',7.8)
        c.drawString(left,11.85*MM,'WORKING PAPER     /     COMPUTER-ASSISTED PROOF')
        c.setFont('Helvetica-Bold',8.65)
        c.drawRightString(right,11.75*MM,f'{ix+1}   /   {len(base.pages)}')
        c.showPage()
        c.save()
        buf.seek(0)
        target=writer.add_page(page)
        target.merge_page(PdfReader(buf).pages[0])
        target.compress_content_streams()
    for ix,data in enumerate(report['pages']):
        for text in data['headings']:
            writer.add_outline_item(title=text,page_number=ix)
    writer.add_metadata({'/Title':DOCS[lang][2],'/Subject':'Computer-assisted proof, working paper. 12 December 2026.'})
    with path.open('wb') as out:writer.write(out)

def build(lang):
    source,stem,_=DOCS[lang]
    text=(ROOT/source).read_text(encoding='utf8')
    body=parse(text,lang)
    WORK.mkdir(parents=True,exist_ok=True)
    OUT.mkdir(parents=True,exist_ok=True)
    temp=WORK/(lang+'.html')
    cssurl=(KATEX/'katex.min.css').as_uri()
    jsurl=(KATEX/'katex.min.js').as_uri()
    temp.write_text(f'<!doctype html><html lang="{lang}"><head><meta charset="utf-8">'+
       f'<link rel="stylesheet" href="{cssurl}"><script src="{jsurl}"></script>'+
       f'<style>{CSS}</style></head><body><article>{body}</article></body></html>',encoding='utf8')
    with sync_playwright() as pw:
        paths=[os.environ.get('CHROME_PATH',''),
               r'C:\Program Files\Google\Chrome\Application\chrome.exe',
               r'C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe',
               '/usr/bin/chromium','/usr/bin/google-chrome']
        exe=next((s for s in paths if Path(s).is_file()),None)
        browser=pw.chromium.launch(executable_path=exe,headless=True,args=[
            '--disable-background-networking','--disable-component-update'])
        page=browser.new_page()
        page.route(re.compile(r'^https?://'),lambda route:route.abort())
        page.goto(temp.as_uri())
        page.emulate_media(media='print')
        report=page.evaluate(LAYOUT)
        (WORK/(lang+'_layout.json')).write_text(json.dumps(report,indent=2,ensure_ascii=False),encoding='utf8')
        pdf=page.pdf(prefer_css_page_size=True,print_background=True,
                     margin={'top':0,'right':0,'bottom':0,'left':0})
        browser.close()
    dest=OUT/(stem+'.pdf')
    merge_pdf(pdf,report,lang,dest)
    print('pages',len(report['pages']),'math scale',report['reduced'])
    for j,r in enumerate(report['pages'],1):
        print(f"{j:2} {r['bottom']:6} mm   {r['i']:3}..{r['j']-1:3}  {r['first'][:24]!r} overflow={r['overflow']}")
    print(dest)
    if any(r['overflow'] or r['bottom']>277 for r in report['pages']):raise ValueError("document overflow")
    return dest

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('lang',choices=list(DOCS),nargs='?',default='zh')
    build(parser.parse_args().lang)
