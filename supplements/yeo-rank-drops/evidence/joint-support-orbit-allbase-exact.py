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
 while x>=2:x/=2;k+=1
 l,u=logsmall(x);return l+k*two[0],u+k*two[1]
L=lambda x:logs(x)[0]
U=lambda x:logs(x)[1]
W=Q(6051,10000)
C=Q(874,10000)*U(2)+Q(113,10000)*(U(3)+U(5))
assert C<Q(1,10)
assert 4<L(64)<U(64)<Q(21,5)
assert Q(5,2)*Q(4591,10000)*Q(8,9)>1
assert W*Q(64,63)<1
hingeMargin=2-Q(5,2)*W-Q(5,8)*(Q(1,10)+Q(1,3))-(2+Q(1,5)+2*W*Q(21,5))/64
assert hingeMargin>Q(1,10)
assert Q(5,2)*Q(7,1)/Q(21,5)>4
assert W*(Q(5,8)+Q(2,64))<1
assert Q(5,2)*64/Q(21,5)>38
assert (Q(76,100)-W)*38>2*W
assert 2*(64-1)>Q(1,10)*(Q(5,8)*64+2)
assert Q(9,64)+Q(5,48)+Q(1,64)<1
print("Uniform hinge surplus > .1*D; lower margin coefficient:",float(hingeMargin))
for b in range(3,17):
 d=2**b;D=d*d;u=D+Q(1,b)
 alo=L(Q(d+1,d))/U(d);ahi=U(Q(d+1,d))/L(d)
 tlo=Q(5,2)*D/U(D)
 rhi=(u-(d+1)*alo)/(1+Q(1,b)+(1-ahi)*tlo/(2*b))
 rounded=(rhi*1000).__ceil__()
 assert rhi<Q(rounded,1000)
 print(f"b={b}, d={d}, q={b*D+1}: h/g >= {rounded/1000:.3f} suffices (upper={float(rhi):.8f})")
