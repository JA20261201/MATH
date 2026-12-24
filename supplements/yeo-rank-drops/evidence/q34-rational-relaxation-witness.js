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
const q=34, Bs=[rat(1158,1000),rat(1112,1000),rat(1092,1000)],eta=rat(4,10000),tau=rat(1,4),A=sub(rat(1),eta),v=rat(1,2),j0=rat(737,1000),x=rat(771,2000),g=rat(0),us=[rat(1),rat(9885,10000),rat(9747,10000)],vs=[v,rat(4883,10000),rat(4667,10000)],RR=rat(133,200),P0=rat(3,250),EUL=expP(S),checks=[];
function ck(name,a){checks.push({name,lo:a[0].toString(),hi:a[1].toString()});if(a[0]<=0n)throw Error(name+" not strict "+a.map(String))}
function ckGE(name,a){checks.push({name,lo:a[0].toString(),hi:a[1].toString()});if(a[0]<0n)throw Error(name+" fail "+a.map(String))}
function U(j,b){
 let z=div(rat(1),b),sq=sqrt(z),lp=log(b);
 let base=mul(b,add(add(log(add(rat(4),sq)),sc(lp,-(j+1),2)),sc(log(A),j,2)));
 let S0=add(sqrt(mul(A,add(rat(16),mul(add(sc(tau,8),A),z)))),mul(eta,sq));
 let common=add(sc(lp,-(j+1),2),sc(log(A),j,2)),old=mul(b,add(add(log(S0),div(mul(sc(EUL,8),eta),mul(S0,S0))),common));
 let L=sc(add(S0,sqrt(add(mul(S0,S0),mul(sc(EUL,64),eta)))),1,2);
 let opt=mul(b,add(add(add(log(L),sub(div(S0,L),rat(1))),div(mul(sc(EUL,8),eta),mul(L,L))),common));
 return imin([base,old,opt]);
}
function F(j,b){
 let D=sub(add(A,b),sc(tau,2)),S00=sqrt(mul(A,add(add(rat(16),A),sc(tau,8)))),S1=add(S00,eta),c=div(add(div(mul(A,add(A,sc(tau,8))),sc(S00,2)),sc(eta,1,2)),S1);
 let L=add(sub(sc(log(S1),2),sc(c,2)),add(sc(log(A),j),add(log(D),div(mul(EUL,eta),A))));
 return add(c,sc(exp(sub(sc(L,1,j+2),rat(1))),j+2,2));
}
function KL(p,u){return add(mul(p,log(div(p,u))),mul(sub(rat(1),p),log(div(sub(rat(1),p),sub(rat(1),u)))))}
function plusKL(p,u){if(p[1]<=u[0])return rat(0);if(p[0]>u[1])return KL(p,u);throw Error("ambiguous KL branch")}
let l1=sub(Bs[0],Bs[1]),l3=sub(Bs[0],Bs[2]),pp=[div(l1,Bs[0]),div(sub(l3,l1),Bs[0]),div(sub(j0,l3),Bs[0]),sub(rat(1),div(j0,Bs[0]))],uu=[sub(rat(1),us[1]),sub(us[1],us[2]),sub(div(v,A),sub(rat(1),us[2])),sub(rat(1),div(v,A))];
let KL4=rat(0);for(let i=0;i<4;i++){ck("positive count"+i,pp[i]);ck("positive energy"+i,uu[i]);KL4=add(KL4,mul(pp[i],log(div(pp[i],uu[i]))))}
ck("bottom L1 complement",sub(div(sub(v,vs[1]),A),uu[0]));
ck("bottom L3 complement",sub(div(sub(v,vs[2]),A),add(uu[0],uu[1])));
ck("u2 >=p2",sub(us[1],div(Bs[1],Bs[0])));
ck("u3/u2>=b3/b2",sub(div(us[2],us[1]),div(Bs[2],Bs[1])));
ck("rank convexity",sub(Bs[2],sub(sc(Bs[1],2),Bs[0])));
ck("trace domain",sub(mul(A,Bs[2]),mul(tau,tau)));
ck("energy",sub(sub(sub(A,sc(g,16)),v),x));
ck("old trace",sub(sub(sub(sub(A,tau),sc(g,20)),v),sc(x,1,2)));
for(let k=1;k<=3;k++){
 let b=Bs[k-1],l=sub(Bs[0],b),z=sub(j0,l),qk=q-2*(k-1),T=rat(qk,32),req=sc(LN2,qk,16),Gamma=add(rat(2),rat(8*138,100*qk)),C=div(rat(1439,1000),mul(Gamma,LN2)),chi=add(rat(1),sc(LN2,8,qk)),K=add(RR,sc(LN2,4,qk)),H4=sub(add(rat(20),sc(RR,15)),sc(LN2,2)),A00=sub(rat(15),sc(LN2,4)),Rplus=add(rat(1),RR);
 ck("char"+k,sub(add(add(mul(sc(T,16),g),mul(C,x)),z),T));
 ck("norm"+k,sub(add(sub(sub(A,b),sc(LN2,1,4)),mul(chi,z)),add(mul(A00,g),v)));
 ck("trace4"+k,sub(add(sub(sub(sub(mul(Rplus,A),mul(RR,b)),sc(LN2,1,8)),tau),mul(K,z)),add(add(mul(H4,g),mul(RR,x)),mul(Rplus,v))));
 let GJ=add(rat(2),rat(8*4909,1000*qk)),CJ=div(rat(775,100),mul(GJ,LN2)),LJ=div(rat(5),mul(GJ,LN2)),MJ=LJ,LM=add(LJ,MJ);
 ck("joint"+k,sub(add(add(mul(sub(sub(sc(T,16),sc(LJ,20)),sc(MJ,15)),g),mul(sub(CJ,LM),x)),mul(add(rat(1),MJ),z)),sub(add(add(add(T,mul(LM,v)),mul(LJ,tau)),mul(MJ,b)),mul(LM,A))));
 for(let ti=11;ti<=15;ti++){let tt=rat(ti,10),LL=mul(tt,sub(log(tt),rat(1)));
  ck("all tangent"+k+"-"+ti,sub(add(sub(add(A,mul(LL,b)),mul(tt,sc(LN2,1,4))),mul(add(neg(LL),mul(tt,sc(LN2,8,qk))),z)),add(mul(sub(add(rat(16),LL),mul(sc(tt,4),LN2)),g),v)));
  ck("even tangent"+k+"-"+ti,sub(add(add(mul(add(rat(1),LL),x),mul(add(sc(LL,15),mul(sc(tt,4),LN2)),g)),mul(LL,v)),add(add(mul(tt,sc(LN2,1,4)),mul(LL,sub(A,b))),mul(sub(LL,mul(tt,sc(LN2,8,qk))),z))));
 }
 let Uj=U(k,b),Fj=F(k,b);
 ck("filtered"+k,sub(Fj,req));
 if(k===1){ck("joint entropy1",sub(sub(Uj,req),sc(mul(b,KL4),1,2)));}
 else{
  let pk=div(z,b),A2=mul(us[k-1],A),cap=sub(add(Uj,sc(mul(b,log(us[k-1])),k,2)),req),loss=rat(0);
  for(let ii=0;ii<k;ii++)loss=add(loss,plusKL(pk,div(vs[ii],A2)));
  ck("chain entropy"+k,sub(cap,sc(mul(b,loss),1,2)));
  ck("last factor entropy"+k,sub(cap,sc(mul(b,KL(pk,div(vs[k-1],A2))),1,2)));
 }
}

 // Monotone average squared energy (bottom to top) across the four groups.
 for(let i=0;i<3;i++)ck("ordered group means"+i,sub(div(uu[i+1],pp[i+1]),div(uu[i],pp[i])));
 // One common norm valuation and determinant valuation works across all powers.
 const alphaCommon=rat(387,10000),valCommon=rat(652,1000),Mcommon=sub(sub(Bs[0],g),j0),Scommon=sub(sub(A,sc(g,16)),v),yCommon=sub(Scommon,x),meCommon=sub(Mcommon,yCommon),TeCommon=sub(add(tau,sc(g,4)),yCommon);
 ck("common even degree positive",meCommon);
 ck("common even trace elementary",sub(sc(x,1,2),TeCommon));
 ck("common strong even trace",sub(sub(sub(x,mul(RR,meCommon)),mul(alphaCommon,LN2)),TeCommon));
 ck("common all-root AMGM log",sub(mul(Mcommon,log(div(Scommon,Mcommon))),mul(sc(alphaCommon,2),LN2)));
 ck("common even-only AMGM log",sub(mul(meCommon,log(div(x,meCommon))),mul(sc(alphaCommon,2),LN2)));
 ck("common original spectral charge",sub(mul(div(rat(1439,1000),LN2),x),add(valCommon,mul(rat(276,100),alphaCommon))));
 ck("common joint spectral charge",sub(mul(div(rat(775,100),LN2),x),add(add(valCommon,mul(rat(9818,1000),alphaCommon)),mul(div(rat(5),LN2),add(TeCommon,meCommon)))));
 for(let k=1;k<=3;k++){let b=Bs[k-1],z=sub(j0,sub(Bs[0],b)),qk=q-2*(k-1);
  ckGE("common alpha lower"+k,sub(alphaCommon,sub(sub(rat(1,8),sc(g,2)),sc(z,4,qk))));
  ckGE("common valuation lower"+k,sub(valCommon,sub(sc(sub(rat(1,16),g),qk),sc(z,2))));
 }

let mn=checks.reduce((x,y)=>BigInt(x.lo)<BigInt(y.lo)?x:y);console.log(JSON.stringify({checks:checks.length,min:mn,all:checks}));
