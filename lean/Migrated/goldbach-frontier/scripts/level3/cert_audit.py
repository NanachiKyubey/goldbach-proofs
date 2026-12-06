#!/usr/bin/env python3
"""Independent integer mean/terminal replay and explicit splits for every active factored key."""
import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import gzip,json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Exact certificate checks require Python assertions.")

DEFAULT_CERT_DIR = Path(__file__).resolve().parents[2] / "certificates"
Q = 10**22

def load(path):
    return json.loads(path.read_bytes())

def save(path, data):
    path.write_text(json.dumps(data,separators=(',',':'))+'\n')

def certificate(doc,rows,marks):
    g=doc['grid'];H=g['H'];t=F(g['L'],H);bs=[F(z,H) for z in doc['cell_knots']]
    theta=F(7,32);sc=doc['scale'];ww=doc['weights'];n=len(ww)
    assert doc['scenario']=='native' and 'grant' not in doc and ww[0]['1']==sc
    assert all(type(x) is int for stage in ww for x in stage.values())
    h=(1+t)/2;assert F(g['h'],H)==h
    assert F(g['y'],H)<=(min(F(13,50),F(1,4)+3*t/38) if g['track']=='s' else F(1,8)+t/4)
    keys={k for st in ww for k,z in st.items() if z}
    assignments={};calls=Counter()
    for key in sorted(keys):
        tag,*ii=key.split('.')
        if tag.startswith('N'):
            assert key in marks and marks[key]['method']=='native' and F(marks[key]['upper'])==h
            calls['native product band']+=1;continue
        if tag[0] not in 'LMBKC':continue
        typ=tag[-1];calls[tag]+=1
        assert typ in ('L','M','B','K') and (typ=='K' or g['track']=='s')
        ids=tuple(map(int,ii));lo=tuple(bs[i] for i in ids);hi=tuple(bs[i+1] for i in ids);k=len(ids)
        cap=F(marks[key]['cap']) if tag.startswith('C') else sum(hi)
        if tag.startswith('C'):assert marks[key]['method']==typ and min(int(z) for z in ii)>=0
        def mx(w):
            left=cap-sum(lo);assert left>0
            res=sum(a*b for a,b in zip(w,lo))
            for i in sorted(range(k),key=w.__getitem__,reverse=True):
                if w[i]<=0:break
                d=min(left,hi[i]-lo[i]);res+=d*w[i];left-=d
            return res
        def form(a,b,v):return tuple(a+b*z for z in v)
        best=None
        def use(label,split,margins):
            nonlocal best
            if min(margins)>0 and (best is None or min(margins)>min(best[2])):best=(label,split,margins)
        for m in range(1,(1<<k)-1):
            v=tuple((m>>i)&1 for i in range(k))
            if typ=='L':
                use('LM-3',m,[1-mx(form(2,-1,v)),2-(1-t)*theta-mx(form(2,3,v)),
                               2-mx(form(2+2*theta,3-4*theta,v)),3-mx(form(4,1,v))])
            if typ=='M' and (m==1 or mx(form(-1,2,v))<=0):
                use('FM-1',m,[1+t-mx(form(2,-1,v)),2-mx(form(3,-1,v)),
                               15+t-mx(form(24,12,v)),14+2*t-mx(form(22,13,v))])
            if typ=='K':
                gate=4-mx(form(7,0,v))
                use('KW-1',m,[gate,3+t-mx(form(6,-1,v)),3+t-mx(form(5,1,v)),2-mx(form(4,-1,v))])
                cm=[gate,2+t-mx(form(4,-1,v)),3+t-mx(form(6,-2,v)),4+t-mx(form(7,1,v)),1-mx(form(2,-1,v))]
                if sum(v)==1:use('KW-1c',m,cm)
                if sum(v)==2:
                    i,j=(a for a in range(k) if v[a]);p=tuple(int(a==i) for a in range(k));q=tuple(int(a==j) for a in range(k))
                    use('KW-1d',m,cm+[1-mx(form(2,-1,p)),1-mx(tuple(2+z-w for z,w in zip(p,q)))])
        if typ=='B':
            for groups in product(range(3),repeat=k):
                for mask in range(1,1<<k):
                    v=tuple((mask>>i)&1 for i in range(k))
                    base=tuple(u+(1,5,2)[j] for u,j in zip(v,groups))
                    use('FM-2',[list(groups),mask],[-mx(tuple(int(j==0)-u for u,j in zip(v,groups))),
                        1-mx(tuple(2*u+(0,1,2)[j] for u,j in zip(v,groups))),
                        2-(1-t)*theta-mx(base),
                        2-mx(tuple(z+2*theta*(u+(0,-1,1)[j]) for z,u,j in zip(base,v,groups)))])
        assert best is not None,(key,cap)
        assignments[key]=dict(method=best[0],allocation=best[1],cap=str(cap),margins=list(map(str,best[2])))
    # Use integer doubled centers and half-widths in two independent slots.
    a=[0]*n;b=[0]*n;ua=[0]*n;ub=[0]*n;record=[];ls=Counter();rs=Counter();seen=set()
    for i,(sig,l,u) in enumerate(rows):
        seen.update(k for k,v in sig)
        p=int(i==0)*sc
        if i==0:assert l==u==Q and dict(sig)=={'1':1}
        D=[sum(st.get(key,0)*v for key,v in sig) for st in ww]
        R=[]
        for j,z in enumerate(D):R.append(max(0,z-p if j==0 else (p if j==1 else R[j-2])-z))
        left=[D[0]]+[-(R[j-1] if j%2 else D[j]) for j in range(1,n)]
        right=[p]+[D[j] if j%2 else R[j-1] for j in range(1,n)]
        for j in range(n):
            a[j]+=(u+l)*left[j];b[j]+=(u+l)*right[j]
            ua[j]+=(u-l)*abs(left[j]);ub[j]+=(u-l)*abs(right[j])
        record.append((u-l,left,right));ls[R[-2]]+=u;rs[R[-1]]+=u
    assert keys<=seen and sum(ls.values())==sum(rs.values())
    def dot(x,y):return sum(v*w for v,w in zip(x,y))
    linear=sum(e*(abs(dot(x,b))+abs(dot(y,a))) for e,x,y in record)
    denom=Q*sc
    mean=F(dot(a,b)-linear-dot(ua,ub),4*denom**2)
    # Monotone coupling of the two empirical upper-mass distributions,
    # equivalent to integrating min of their level-set tail masses.
    aa=sorted(ls.items());bb=sorted(rs.items());i=j=0;qm=aa[i][1];qn=bb[j][1];total=0
    while i<len(aa) and j<len(bb):
        w=min(qm,qn);total+=w*aa[i][0]*bb[j][0];qm-=w;qn-=w
        if not qm:
            i+=1
            if i<len(aa):qm=aa[i][1]
        if not qn:
            j+=1
            if j<len(bb):qn=bb[j][1]
    guard=F(sum(ls.values())*total,denom**2);net=mean-guard-F(1,10**12)
    return dict(target=str(t),track=g['track'],stages=n,coefficients=[len(w) for w in ww],
                signatures=len(rows),methods=dict(Counter(v['method'] for v in assignments.values())),
                columns=dict(calls),minimum_slack=str(min(F(z) for rec in assignments.values() for z in rec['margins'])),
                mean=str(mean),terminal=str(guard),net=str(net),assignments=assignments)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('base');p.add_argument('score');p.add_argument('--verify',action='store_true');p.add_argument('--cert-dir',type=Path,default=DEFAULT_CERT_DIR);x=p.parse_args()
    cert_dir=x.cert_dir
    score=cert_dir/(x.score+'.json');doc=load(score)
    with gzip.open(cert_dir/(x.base+'-rows.gz'),'rt') as f:rows=json.load(f)
    m=load(cert_dir/(x.base+'-marks.json'));rec=certificate(doc,rows,m)
    rec['score_sha256']=sha256(score.read_bytes()).hexdigest()
    assert F(rec['net'])>0 and rec['net']==load(cert_dir/(x.score+'-price.json'))['price']['correlated']
    dest=cert_dir/(x.score+'-audit.json')
    if x.verify:assert rec==load(dest)
    else:save(dest,rec)
    print(x.score,rec['target'],rec['methods'],rec['minimum_slack'],float(F(rec['net'])),flush=True)
