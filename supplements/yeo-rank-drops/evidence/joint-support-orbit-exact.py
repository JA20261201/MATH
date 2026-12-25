from fractions import Fraction as Q
def logsmall(x):
 t=(x-1)/(x+1)
 assert 0<=t<=Q(1,3)
 s=sum((2*t**(2*i+1)/(2*i+1) for i in range(32)),Q(0))
 return s,s+2*t**65/(65*(1-t*t))
two=logsmall(Q(2))
def logs(x):
 x=Q(x)
 if x<1:
  l,u=logs(1/x);return -u,-l
 k=0
 while x>=2: x/=2;k+=1
 l,u=logsmall(x)
 return l+k*two[0],u+k*two[1]
L=lambda x:logs(x)[0]
U=lambda x:logs(x)[1]
T=Q(1169,100);d=Q(16);z=Q(19)
weights=[Q(i,10**4) for i in (4591,247,874,113,113)]
W=sum(weights)+weights[-1]
a=(T+2)*weights[0]
clow=a*L(z)/(z-1)
assert clow>1
S=d-1-sum(w*U(x) for w,x in zip(weights,(d,d-1,2*d-1,3*d-1,5*d*d-5*d+1)))
assert (T+2)*S>Q(31,2)*T
slow=(T+2)*(d-W*d/(d-1));supper=(T+2)*(d-W)
post=(T+2)*(z-W*z/(z-1))-2*z
assert post>supper>slow>0
assert slow*L(d)>(T+2)*(d-1)
C=weights[2]*U(2)+weights[3]*U(3)+weights[-1]*U(5)
eta=Q(76,100)*T-(T+2)*W
margin=2*(z-1)+eta*L(z)-(T+2)*C
assert eta>0 and margin>0
assert z-1>Q(13,10)*U(z);assert z>Q(13,10)
alow=L(Q(5,4))/U(4);aup=U(Q(5,4))/L(4)
ratio=(Q(33,2)-(5+Q(11,67))*alow)/(Q(3,2)+(1-aup)*T/4)
assert ratio<Q(3965,1000)
assert 4*Q(116,100)*L(2)>33*Q(74,1000)
print("Entropy coefficient lower:",float(clow))
print("Hinge at16 surplus lower:",float((T+2)*S-Q(31,2)*T))
print("Post-cut tangent slope lower vs upper:",float(post),float(supper))
print("Radial surplus beyond cutoff lower:",float(margin))
print("Final geometric ratio upper:",float(ratio))
print("Independent exact arithmetic checks all passed")
