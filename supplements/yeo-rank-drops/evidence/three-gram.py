"""Three-term auxiliary families; stdlib, rational logs and root isolates."""
from pathlib import Path
exec(Path(__file__).with_name('mixed-angular.py').read_text().split('for label,rows,ds')[0])
def cert(name,weights,cu,delta):
    rows=[(Q(w,10**6),l,r) for w,l,r in zip(weights,[1,1,2],[0,-1,-1]) if w]
    der=lambda x:1-sum(w*l/(l*x+r) for w,l,r in rows)
    d=Q(delta,1000); c=Q(cu,1000)
    eps=Q(1,10**7)
    P=sorted(set(-Q(r,l) for w,l,r in rows))
    fibs=[(left+eps,right-eps,0,0) for left,right in zip(P,P[1:])]
    fibs += [(1+eps,Q(4),slope,off) for slope,off in [(c,0),(Q(54,100)+d,0),(kl+d,b_up)]]
    mb=None
    for l,u,sl,off in fibs:
        prime=lambda x:der(x)-sl/x
        assert prime(l)<0<prime(u)
        while u-l>Q(1,10**8):
            v=(l+u)/2
            if prime(v)>0:u=v
            else:l=v
        lb=l-1-sum(w*log(max(abs(A*u+B),abs(A*l+B)))[1] for w,A,B in rows)-sl*log(u)[1]-off
        if mb is None or lb<mb:mb=lb
        if lb<=0: print(name,'fail',float(lb),float(l),float(sl));return False
    f16=15-sum(w*log(Q(16)*A+B)[1] for w,A,B in rows)
    print(name,'weights',weights,'c',c,'delta',d,'f16>',int(f16*10**8),'/1e8','scalar>',int(mb*10**8),'/1e8','direct slope >=',int(10**6*(der(16)-c/16)),'angular >=',int(10**6*(der(16)-(kl+d)/16)),'/1e6')
    return True
assert cert('lowL',(562000,69020,31720),730,190)
assert cert('alpha4',(595000,95850,8020),769,175)
assert cert('alpha4angular',(582000,84920,16330),742,201)
assert cert('highL',(721000,38160,0),569,29)
