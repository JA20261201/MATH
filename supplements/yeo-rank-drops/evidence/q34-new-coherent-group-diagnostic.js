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

const b1=rat(1098279,1000000),b2=rat(1071667,1000000),b3=rat(1047987,1000000),eta=rat(51107,1000000),tau=rat(211231,1000000),v=rat(511935,1000000),j0=rat(743409,1000000),u2=rat(988967,1000000),u3=rat(978155,1000000),v1=rat(501244,1000000),v2=rat(490828,1000000),p0=rat(74319,1000000),L1=rat(15091,1000000),eta0=rat(50288,1000000),I=rat(2392,10000);
const A=sub(rat(1),eta),m=sub(b1,j0),z2=sub(b2,m),z3=sub(b3,m),n=[m,z3,sub(b2,b3),sub(b1,b2)],E0=sub(A,v),E1=sub(mul(A,u3),E0),E2=mul(A,sub(u2,u3)),E3=mul(A,sub(rat(1),u2)),E=[E0,E1,E2,E3];
function cat(g,e){return mul(g,log(div(e,g)))}
function H(gs,es){let w=rat(0);for(let i=0;i<gs.length;i++)w=add(w,cat(gs[i],es[i]));return sc(w,1,2)}
function ck(x,name){if(x[0]<=0n)throw Error(name+" not strict: "+x.map(String));return x[0].toString()}
let checks={};for(let i=0;i<3;i++)checks["ordered"+i]=ck(sub(div(E[i],n[i]),div(E[i+1],n[i+1])),"ordered");
const extra=sub(eta,eta0),y=[E0,E1,E2,add(E3,extra)];checks.extraPositive=ck(extra,"eta split");
checks.lastWaterOnly=ck(sub(div(E2,n[2]),div(y[3],n[3])),"last fill below next");
let splitB=cat(p0,eta0);for(let i=0;i<4;i++)splitB=add(splitB,cat(n[i],y[i]));splitB=neg(splitB);
const log4=sc(LN2,2),Imax=add(add(sc(L1,2),mul(sc(p0,2),log4)),sc(eta0,1,16)),skew=sub(sc(L1,2),mul(p0,log(div(p0,eta0))));
checks.splitMargin=ck(sub(I,splitB),"split surviving");checks.glueMargin=ck(sub(Imax,I),"glue");checks.skew=ck(skew,"skew");
let H0=H(n,E);checks.waterActive=ck(sub(add(E1,E2),v1),"budget");
let e1=sub(v1,E2),e2=E2;checks.waterClamp=ck(sub(e1,div(mul(v1,z3),z2)),"stationary below lower");checks.waterFeasible=ck(sub(E1,e1),"e1 cap");
const H1=H([m,z3,n[2]],[E0,e1,e2]);checks.v2Active=ck(sub(E1,v2),"v2 cap");
const H2=H([m,z3],[E0,v2]);checks.v0Inactive=ck(sub(v,E1),"v0");checks.v1Inactive=ck(sub(v1,E1),"v1");
const HX0=H([m,z3],[E0,E1]),HX1=HX0,kink=sub(E1,v2);checks.kinkPositive=ck(kink,"kink");checks.kinkBelowEta=ck(sub(eta,kink),"kink below eta");
const stationary=sub(div(mul(m,add(add(E0,E1),eta)),b3),E0);checks.stationaryNeg=ck(neg(stationary),"stationary outside");
const C0=H([m,z3],[E0,add(v2,eta)]),C1=H([m,z3],[add(E0,eta),E1]),Ck=H([m,z3],[add(E0,kink),add(v2,eta)]);
let CF=[max(C0[0],max(C1[0],Ck[0])),max(C0[1],max(C1[1],Ck[1]))];
let B=neg(add(add(HX0,HX1),CF));checks.noTail=ck(sub(b3,rat(1)),"b3≥1");
let commonMargin=sub(I,B);
function U(j,b){let z=div(rat(1),b),sq=sqrt(z),lp=log(b),eu=expP(S);let base=mul(b,add(add(log(add(rat(4),sq)),sc(lp,-(j+1),2)),sc(log(A),j,2)));let S0=add(sqrt(mul(A,add(rat(16),mul(add(sc(tau,8),A),z)))),mul(eta,sq));let common=add(sc(lp,-(j+1),2),sc(log(A),j,2)),old=mul(b,add(add(log(S0),div(mul(sc(eu,8),eta),mul(S0,S0))),common));let L=sc(add(S0,sqrt(add(mul(S0,S0),mul(sc(eu,64),eta)))),1,2);let opt=mul(b,add(add(add(log(L),sub(div(S0,L),rat(1))),div(mul(sc(eu,8),eta),mul(L,L))),common));return imin([base,old,opt]);}
const U3=U(3,b3),req3=sc(LN2,30,16);
const upper=add(add(add(add(sub(U3,L1),mul(sub(b1,b3),log4)),sc(eta,1,16)),neg(sc(mul(b3,log(div(A,b3))),3,2))),add(add(H0,H1),H2));
let nestedMargin=sub(upper,req3);checks.commonMargin=ck(commonMargin,"joint common survives");checks.nestedMargin=ck(nestedMargin,"joint nested survives");
function fmt(x){return x.map(String)}
console.log(JSON.stringify({scale:String(S),checks,splitB:fmt(splitB),I:fmt(I),Imax:fmt(Imax),splitMargin:fmt(sub(I,splitB)),glueMargin:fmt(sub(Imax,I)),skew:fmt(skew),H:[H0,H1,H2].map(fmt),commonB:fmt(B),commonMargin:fmt(commonMargin),nestedUpper:fmt(upper),req3:fmt(req3),nestedMargin:fmt(nestedMargin)}));
