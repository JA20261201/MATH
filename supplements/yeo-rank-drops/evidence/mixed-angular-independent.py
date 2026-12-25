from fractions import Fraction as F
def log0(x):
 d=(x-1)/(x+1); K=14
 v=2*sum(d**(2*j+1)/(2*j+1) for j in range(K));t=F(9,4*(2*K+1)*3**(2*K+1))
 assert 0<=d<=F(1,3)
 return v,v+t
l2=log0(F(2))
def log(x):
 assert x>0
 n=x.numerator.bit_length()-x.denominator.bit_length()
 xp=x/(F(2)**n)
 if xp<1:xp*=2;n-=1
 assert 1<=xp<2
 a,b=log0(xp); c,d=l2
 return a+(c if n>=0 else d)*n,b+(d if n>=0 else c)*n
fm=[(579930,1,0),(31700,1,-1),(30985,2,-1),(13106,3,-2),(1236,5,-3)]
data=[
('two',[(680000,1,0),(60000,1,-1)],'12.95215','.655','.115','.91256','.89412'),
('five-linear',fm,'13.144298219','.604','.064','.92095','.90251')]
for nm,ws,*args in [('threeA',(562000,69020,31720),'13.14596943','.730','.190','.912602','.894164'),('threeB',(595000,95850,8020),'13.06320252','.769','.175','.907842','.892780'),('threeC',(582000,84920,16330),'13.10030872','.742','.201','.910535','.892160'),('highL',(721000,38160,0),'12.89762433','.569','.029','.916831','.898393')]:data.append((nm,[(w,a,b) for w,a,b in zip(ws,[1,1,2],[0,-1,-1]) if w],*args))
k=F('.835'); v=F('1.595'); offs=v-1-v*log(v)[0]
for nm,rows,*cs in data:
 FF,c,d,t,j=map(F,cs);rows=[(F(w,10**6),a,b) for w,a,b in rows];poles=sorted(set(-F(b,a) for w,a,b in rows)); tiny=F(1,1<<20)
 def der(x,ell):return 1-ell/x-sum(w*a/(a*x+b) for w,a,b in rows)
 def lower(x,y,ell,O):return x-1-sum(w*log(max(abs(a*x+b),abs(a*y+b)))[1] for w,a,b in rows)-ell*log(y)[1]-O
 residual=[]
 for x,y,ell,o in [(a+tiny,b-tiny,F(0),F(0)) for a,b in zip(poles,poles[1:])]+[(1+tiny,F(7),s,o1) for s,o1 in [(c,0),(F('.54')+d,0),(k+d,offs)]]:
  assert der(x,ell)<0<der(y,ell)
  while y-x>F(1,1<<35):
   med=(x+y)/2
   if der(med,ell)>0:y=med
   else:x=med
  residual.append(lower(x,y,ell,o))
 assert min(residual)>0 and lower(F(16),F(16),F(0),0)>FF
 assert der(F(16),c)>=t and der(F(16),k+d)>=j
 print(nm,'positive_min_floor_1e-8:',int(min(residual)*10**8),'all 3 published constants verified.')
