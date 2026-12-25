const S=1000000000n; const Z=0n, ONE=S;
function fl(a,b){if(b<=0n)throw Error("bad denominator");let q=a/b;return a<0n&&a%b!==0n?q-1n:q}
function ce(a,b){return -fl(-a,b)}
function rat(a,b=1){a=BigInt(a);b=BigInt(b);return [fl(a*S,b),ce(a*S,b)]}
function add(a,b){return [a[0]+b[0],a[1]+b[1]]}
function neg(a){return [-a[1],-a[0]]}
function sub(a,b){return add(a,neg(b))}
function mul(a,b){let A=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];let lo=A.reduce((x,y)=>x<y?x:y),hi=A.reduce((x,y)=>x>y?x:y);return [fl(lo,S),ce(hi,S)]}
function sc(a,n,d=1){n=BigInt(n);d=BigInt(d);return n>=0n?[fl(a[0]*n,d),ce(a[1]*n,d)]:[fl(a[1]*n,d),ce(a[0]*n,d)]}
function div(a,b){if(b[0]<=0n)throw Error("nonpositive interval divisor");let A=[];for(let x of a)for(let y of b)A.push([fl(x*S,y),ce(x*S,y)]);return [A.map(x=>x[0]).reduce((x,y)=>x<y?x:y),A.map(x=>x[1]).reduce((x,y)=>x>y?x:y)]}
function isqrt(n){if(n<0n)throw Error("negative sqrt");if(n<=1n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
function sqrt(a){if(a[1]<0n)throw Error("negative sqrt box");let lo=isqrt((a[0]<0n?0n:a[0])*S),hi=isqrt(a[1]*S);return [lo,hi*hi===a[1]*S?hi:hi+1n]}
function point(x){return [x,x]}
const lncache=new Map();
function lnMant(p,q){let t=[fl((p-q)*S,p+q),ce((p-q)*S,p+q)];let v=t,t2=mul(t,t),res=[0n,0n];for(let i=0;i<12;i++){res=add(res,sc(v,2,2*i+1));v=mul(v,t2)}return [res[0],res[1]+1n]}
const LN2=lnMant(2n,1n);
function lnP(x){if(x<=0n)throw Error("log nonpositive");let old=lncache.get(x);if(old!==undefined)return old;let p=x,q=S,k=0;while(p<q){p*=2n;k--}while(p>=2n*q){q*=2n;k++}let y=add(lnMant(p,q),sc(LN2,k));if(lncache.size<200000)lncache.set(x,y);return y;}
function log(a){return [lnP(a[0])[0],lnP(a[1])[1]]}
function expP(x){if(x<0n){let v=expP(-x);return div(rat(1),v)}let k=0,den=1n;while(x>den*S){den*=2n;k++}let y=[fl(x,den),ce(x,den)],term=rat(1),res=term;for(let i=1;i<=16;i++){term=sc(mul(term,y),1,i);res=add(res,term)}res=[res[0],res[1]+1n];for(let i=0;i<k;i++)res=mul(res,res);return res}
function max(a,b){return a>b?a:b}function min(a,b){return a<b?a:b}

function exp(a){return [expP(a[0])[0],expP(a[1])[1]]}
function imin(A){return [A.reduce((x,y)=>min(x,y[0]),A[0][0]),A.reduce((x,y)=>min(x,y[1]),A[0][1])]}

const ONEp=rat(1), Zp=rat(0), LL2=LN2, LD2=sc(LN2,2), EUL=expP(S), RR=rat(133,200), AL=rat(69,50), ALJ=rat(4909,1000), BE=rat(1439,1000), BJ=rat(31,4);
const vals=[1101021,1071054,1047106,52154,209928,511700,743219,358965,77023,76830,75951,37848,639052,990474,977427,502428,489701,74347,14881,75426,69404,10483,11147,12255,50011,-108032,-90890,-82740,-16326,-9393,-8614,60,80].map(n=>rat(n,1000000));
const [b1,b2,b3,eta,tau,v,j0,x,y,mo,To,al,val,u2,u3,v1,v2,p0,L1,P,G,e02,e03,e13,eta0,logP0,logP1,logP2,logC02,logC03,logC13,L2,L3]=vals;
const A=sub(ONEp,eta),Bs=[b1,b2,b3],Zs=Bs.map(b=>sub(j0,sub(b1,b))),Vs=[v,v1,v2],Us=[ONEp,u2,u3],As=Us.map(u=>mul(A,u)),ls=[Zp,sub(b1,b2),sub(b2,b3)],M=sub(b1,j0),me=sub(M,mo),Te=sub(tau,To),xi=sub(sub(sub(A,v),x),y),qs=[34,32,30],req=qs.map(q=>sc(LN2,q,16));
const I=rat(23895,100000),checks=[];
function ck(n,m){checks.push({n,lo:String(m[0]),hi:String(m[1])});if(m[0]<=0n)throw Error(n+" "+m.map(String))}
function ckGE(n,m){checks.push({n,lo:String(m[0]),hi:String(m[1])});if(m[0]<0n)throw Error(n+" "+m.map(String))}
function sm(a){let x=Zp;for(let y of a)x=add(x,y);return x}
function imax(A){return [A.reduce((x,y)=>max(x,y[0]),A[0][0]),A.reduce((x,y)=>max(x,y[1]),A[0][1])]}
function root(a,k){if(k===1)return a;if(k===2)return sqrt(a);if(a[0]<0n)throw Error("negative root");function f(n){let target=n*S**BigInt(k-1),l=0n,h=max(S,n)+S;while(h**BigInt(k)<=target)h*=2n;while(h-l>1n){let m=(l+h)>>1n;if(m**BigInt(k)<=target)l=m;else h=m}return l}let l=f(a[0]),h=f(a[1]);return [l,h**BigInt(k)===a[1]*S**BigInt(k-1)?h:h+1n]}
function pow(a,k){let r=ONEp;for(let i=0;i<k;i++)r=mul(r,a);return r}
function KL(p,u){let op=sub(ONEp,p),ou=sub(ONEp,u);return add(mul(p,log(div(p,u))),mul(op,log(div(op,ou))))}
function plusKL(p,u){if(p[1]<=u[0])return Zp;if(p[0]>u[1])return KL(p,u);throw Error("ambiguous KL branch")}
function rawU(j,b){
 let z=div(ONEp,b),sq=sqrt(z),lp=log(b),common=add(sc(lp,-(j+1),2),sc(log(A),j,2));
 let base=mul(b,add(log(add(rat(4),sq)),common));
 let S0=add(sqrt(mul(A,add(rat(16),mul(add(sc(tau,8),A),z)))),mul(eta,sq));
 let old=mul(b,add(add(log(S0),div(mul(sc(EUL,8),eta),mul(S0,S0))),common));
 let L=sc(add(S0,sqrt(add(mul(S0,S0),mul(sc(EUL,64),eta)))),1,2);
 let opt=mul(b,add(add(add(log(L),sub(div(S0,L),ONEp)),div(mul(sc(EUL,8),eta),mul(L,L))),common));
 return imin([base,old,opt]);
}
function oldF(j,b){
 let D=sub(add(A,b),sc(tau,2)),S00=sqrt(mul(A,add(add(rat(16),A),sc(imax([tau,Zp]),8)))),S1=add(S00,eta),c=div(add(div(mul(A,add(A,sc(imax([tau,Zp]),8))),sc(S00,2)),sc(eta,1,2)),S1);
 let L=add(sub(sc(log(S1),2),sc(c,2)),add(sc(log(A),j),add(log(D),div(mul(EUL,eta),A))));
 return add(c,sc(exp(sub(sc(L,1,j+2),ONEp)),j+2,2));
}
// Elementary arithmetic prechecks.
if(18n*S>=200n*3n**25n)throw Error("ln tail");let fac=1n;for(let i=2n;i<=17n;i++)fac*=i;if(2n*S>=fac)throw Error("exp tail");
for(let [n,a] of [["b1",sub(b1,rat(7,10))],["b2",sub(b2,rat(45,100))],["b3",sub(b3,rat(35,100))],["b1 upper",sub(rat(16,10),b1)],["eta",eta],["eta max",sub(rat(1,4),eta)],["l2",ls[1]],["l3",ls[2]],["rank convex",sub(ls[1],ls[2])],["trace domain",sub(mul(A,b3),mul(tau,tau))],["nil rank3",Zs[2]],["nonzero degree",M],["v2",v2],["v1-v2",sub(v1,v2)],["v-v1",sub(v,v1)],["x",x],["y",y],["me",me],["mo",mo],["xi",xi],["al",al],["val",val],["odd degree",sub(y,mo)],["odd trace",sub(y,To)],["Te Cauchy",sub(mul(me,x),mul(Te,Te))],["To Cauchy",sub(mul(mo,y),mul(To,To))],["elementary even trace",sub(sc(x,1,2),Te)],["strong even trace",sub(sub(sub(x,mul(RR,me)),mul(al,LN2)),Te)],["common even log",sub(mul(me,log(div(x,me))),mul(sc(al,2),LN2))],["all norm log",sub(mul(M,log(div(add(x,y),M))),mul(sc(al,2),LN2))],["spectral",sub(div(mul(BE,x),LN2),add(val,sc(mul(AL,al),2)))],["joint spectral",sub(div(mul(BJ,x),LN2),add(add(val,sc(mul(ALJ,al),2)),div(sc(add(Te,me),5),LN2)))],["P",P],["G",G],["P≤mo",sub(mo,P)],["G≤P",sub(P,G)],["plus-one odd trace",sub(add(y,P),sc(To,2))],["u3",u3],["u2≤1",sub(ONEp,u2)],["u3≤u2",sub(u2,u3)],["u2≥p2",sub(u2,div(b2,b1))],["u3/u2≥p3",sub(div(u3,u2),div(b3,b2))]])ck(n,a);
for(let i=0;i<3;i++){let z=Zs[i],q=qs[i];ck("group V"+i,sub(val,sub(rat(q,16),sc(z,2))));ck("group al"+i,sub(al,sub(rat(1,8),sc(z,4,q))));}
ck("p0",p0);ck("L1",L1);ck("eta0",eta0);ck("eta remainder",sub(eta,eta0));ck("skew tangent-free",sub(sc(L1,2),mul(p0,log(div(p0,eta0)))));
let Imax=add(add(sc(L1,2),sc(mul(p0,LD2),2)),sc(eta0,1,16));ck("common I gluing",sub(Imax,I));
let tt=add(b1,p0),zz=add(j0,p0),cap=add(v,eta),frac=div(zz,tt);
ck("common discr1 double",sub(I,mul(tt,add(log(tt),plusKL(frac,cap)))));
for(let j=2;j<=3;j++){
 let b=Bs[j-1],z=Zs[j-1],aa=As[j-2],B=Zp;
 for(let i=0;i<j;i++){let ai=add(aa,i===j-1?eta:Zp),ci=add(Vs[i],i===j-1?eta:Zp),fr=div(z,b);
  ck("discr cap"+j+i,sub(ai,ci));ck("discr nil"+j+i,ci);
  B=add(B,sc(mul(b,add(log(div(b,ai)),plusKL(fr,div(ci,ai)))),1,2));}
 ck("common discr"+j,sub(I,B));
}
let pp=[div(ls[1],b1),div(ls[2],b1),div(Zs[2],b1),div(M,b1)],uu=[sub(ONEp,u2),sub(u2,u3),sub(div(v,A),sub(ONEp,u3)),sub(ONEp,div(v,A))],kl4=Zp;
for(let i=0;i<4;i++){ck("positive count"+i,pp[i]);ck("positive energy"+i,uu[i]);kl4=add(kl4,mul(pp[i],log(div(pp[i],uu[i]))));if(i>0)ck("ordered means"+i,sub(div(uu[i],pp[i]),div(uu[i-1],pp[i-1])));}
ck("bottom L2 complement",sub(div(sub(v,v1),A),uu[0]));ck("bottom L3 complement",sub(sub(div(sub(v,v2),A),uu[0]),uu[1]));
ck("e02",e02);ck("e03",e03);ck("e13",e13);ck("e02≥bottom",sub(e02,mul(A,sub(ONEp,u2))));ck("e02+e03≥bottom",sub(add(e02,e03),mul(A,sub(ONEp,u3))));
let layer=[[Zp,e02,e03],[Zp,Zp,e13],[Zp,Zp,Zp]],LC=[[Zp,logC02,logC03],[Zp,Zp,logC13],[Zp,Zp,Zp]],LP=[logP0,logP1,logP2],Ws=[],Ls=[L1,L2,L3];
for(let t=0;t<3;t++){let cand=[sub(A,v)],sum=Zp;for(let j=t;j<3;j++){sum=add(sum,layer[t][j]);cand.push(add(sub(As[j],Vs[t]),sum));ck("remaining nil energy"+t+j,sub(Vs[t],sum));}
 let w=imin(cand);Ws.push(w);ck("nonnil energy"+t,sub(sub(w,x),y));}
for(let j=1;j<=2;j++){ck("nonnegative L"+(j+1),Ls[j]);let ell=ls[j],l=sub(sub(Ls[j-1],mul(ell,LD2)),sc(eta0,1,32));for(let t=0;t<j;t++){ck("layer log cap"+t+j,sub(mul(sc(ell,1,2),log(div(layer[t][j],ell))),LC[t][j]));l=sub(l,LC[t][j]);}ck("actual L propagation"+j,sub(Ls[j],l));}
ck("first grouped",sub(sub(sub(rawU(1,b1),L1),sc(mul(b1,kl4),1,2)),req[0]));
for(let j=1;j<=3;j++){
 let b=Bs[j-1],z=Zs[j-1],sum=Zp;
 for(let t=0;t<j;t++){let ne=Vs[t],rr=LP[t];for(let i=t+1;i<j;i++){ne=sub(ne,layer[t][i]);rr=sub(rr,LC[t][i]);}let capR=sc(add(mul(z,log(div(ne,z))),mul(M,log(div(Ws[t],M)))),1,2);ck("actual raw factor cap"+j+t,sub(capR,rr));sum=add(sum,rr);}
 ck("coherent raw"+j,sub(sub(add(sub(rawU(j,b),sc(mul(b,log(div(A,b))),j,2)),sum),Ls[j-1]),req[j-1]));
 let cap=add(rawU(j,b),sc(mul(b,log(Us[j-1])),j,2)),loss=Zp;
 for(let t=0;t<j;t++)loss=add(loss,sc(mul(b,plusKL(div(z,b),div(Vs[t],As[j-1]))),1,2));
 ck("old chain"+j,sub(sub(sub(cap,loss),Ls[j-1]),req[j-1]));
 let beta=sub(b,G),D=sub(add(A,b),sc(tau,2)),ca=sub(A,G),Sg=add(sqrt(mul(A,add(rat(16),div(sub(add(sc(tau,8),A),sc(G,9)),beta)))),div(eta,sqrt(beta))),L=sc(add(Sg,sqrt(add(mul(Sg,Sg),mul(sc(EUL,64),eta)))),1,2);
 let pi=sub(P,G);ck("filter beta"+j,beta);ck("filter D"+j,D);ck("filter ca"+j,ca);ck("filter plus dim"+j,sub(beta,pi));
 let fstack=mul(beta,sm([log(L),sub(div(Sg,L),ONEp),div(mul(sc(EUL,8),eta),mul(L,L)),sc(log(div(ONEp,beta)),1,2)]));
 let fpart=sc(mul(beta,sub(log(div(D,beta)),plusKL(div(pi,beta),div(xi,D)))),1,2),xpart=sc(mul(beta,log(div(ca,beta))),j,2);
 let coeff=j===2?sqrt(rat(2)):sc(root(rat(j),j),j*j,2);
 let dAng=add(mul(coeff,root(mul(xi,pow(A,j-1)),j)),sc(sqrt(mul(P,xi)),j));
 let anglePart=add(dAng,sc(mul(sub(beta,pi),log(div(sub(ca,pi),sub(beta,pi)))),j,2));
 ck("filtered actual"+j,sub(sm([fstack,fpart,imin([xpart,anglePart])]),req[j-1]));
 ck("filtered old"+j,sub(oldF(j,b),req[j-1]));
}
// Joint singular quotas (same E0 across powers).
let En=[sub(A,v),sub(mul(A,u3),sub(A,v)),mul(A,sub(u2,u3)),mul(A,sub(ONEp,u2))],nn=[M,Zs[2],ls[2],ls[1]];
// Rank-one split: leftover U energy after shared U0; convex waterfill all to bottom group.
let leftover=sub(eta,eta0),Ef=En.slice();Ef[3]=add(Ef[3],leftover);let level=div(Ef[3],nn[3]);
for(let i=0;i<3;i++)ck("split waterfill order"+i,sub(div(En[i],nn[i]),level));
let Bsplit=add(mul(p0,log(div(p0,eta0))),sm(nn.map((n,i)=>mul(n,log(div(n,Ef[i]))))));
ck("common discr1 split",sub(I,Bsplit));
for(let j=2;j<=3;j++){
 let b=Bs[j-1],z=Zs[j-1],sumU=Zp;
 for(let t=0;t<j-1;t++)sumU=add(sumU,LP[t]);
 let aa=add(As[j-1],eta),cc=imin([aa,add(Vs[j-1],eta)]),Fbar=sc(mul(b,sub(log(div(aa,b)),plusKL(div(z,b),div(cc,aa)))),1,2);
 ck("partial layer derivative domain"+j,sub(b,div(ONEp,sc(EUL,16))));
 ck("partial layer common"+j,sub(I,sm([L1,neg(mul(sub(b1,b),LD2)),neg(sc(eta,j-2,32)),neg(sumU),neg(Fbar)])));
}
let h0=sc(sm(nn.map((n,i)=>mul(n,log(div(En[i],n))))),1,2),a1,a2;
if(add(En[1],En[2])[1]<=v1[0]){a1=En[1];a2=En[2]}else if(add(En[1],En[2])[0]>v1[1]){a1=imax([Zp,sub(v1,En[2]),imin([En[1],div(mul(v1,nn[1]),add(nn[1],nn[2]))])]);a2=sub(v1,a1)}else throw Error("waterfill branch");
let h1=sc(sm([mul(M,log(div(En[0],M))),mul(nn[1],log(div(a1,nn[1]))),mul(nn[2],log(div(a2,nn[2])))]),1,2);
let h2=sc(add(mul(M,log(div(En[0],M))),mul(nn[1],log(div(imin([En[1],v2]),nn[1])))),1,2);
ck('nested quota interlace',sub(a1,imin([En[1],v2])));
let Hs=[h0,h1,h2];for(let t=0;t<3;t++)ck('actual restored quota'+t,sub(Hs[t],LP[t]));
for(let j=2;j<=3;j++){
 let b=Bs[j-1],h=sm(LP.slice(0,j));ck("joint quota nested"+j,sub(sm([rawU(j,b),neg(L1),mul(sub(b1,b),LD2),sc(eta0,j-1,32),neg(sc(mul(b,log(div(A,b))),j,2)),h]),req[j-1]));
 let z=Zs[j-1],E0=En[0],Ei=sub(As[j-1],E0),sum=Zp;
 for(let i=0;i<j-1;i++)sum=add(sum,sc(add(mul(M,log(div(E0,M))),mul(z,log(div(imin([Ei,Vs[i]]),z)))),1,2));
 let estar=sub(div(mul(M,sm([E0,Ei,eta])),add(M,z)),E0),kink=sub(Ei,Vs[j-1]),clamp=e=>imax([Zp,imin([eta,e])]);
 let Hf=imax([Zp,eta,clamp(kink),clamp(estar)].map(e=>sc(add(mul(M,log(div(add(E0,e),M))),mul(z,log(div(imin([sub(add(Ei,eta),e),add(Vs[j-1],eta)]),z)))),1,2)));
 let tail=sc(mul(sub(Bs[j-2],b),imax([Zp,log(div(ONEp,b))])),j,2);
 ck("joint quota common"+j,sm([I,sum,Hf,tail]));
}
// New root split-U graph bound (diagnostic: excludes this pre-split witness).
let zN=div(ONEp,b1),SNew=add(sqrt(mul(A,add(rat(16),mul(add(sc(tau,8),A),zN)))),mul(sqrt(mul(eta,sub(eta,eta0))),sqrt(zN)));
let LNew=sc(add(SNew,sqrt(add(mul(SNew,SNew),mul(sc(EUL,64),eta)))),1,2);
let Unew=add(mul(b1,sm([log(LNew),sub(div(SNew,LNew),ONEp),div(mul(sc(EUL,8),eta),mul(LNew,LNew)),neg(log(b1)),sc(log(A),1,2)])),sc(eta0,1,32));
let newGap=sub(req[0],sub(sub(Unew,L1),sc(mul(b1,kl4),1,2)));
if(newGap[0]<=0n)throw Error("new split diagnostic not excluded");
console.log(JSON.stringify({newU1:Unew.map(String),newGap:newGap.map(String)}));
let mn=checks.reduce((x,y)=>BigInt(x.lo)<BigInt(y.lo)?x:y);console.log(JSON.stringify({count:checks.length,min:mn,all:checks,Ws:Ws.map(a=>a.map(String)),Hs:Hs.map(a=>a.map(String))}));
