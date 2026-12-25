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

const b1=rat(1098279,1000000),b2=rat(1071667,1000000),b3=rat(1047987,1000000),eta=rat(51107,1000000),eta0=rat(50288,1000000),tau=rat(211231,1000000),L1=rat(15091,1000000),p0=rat(74319,1000000),v=rat(511935,1000000),j0=rat(743409,1000000),u2=rat(988967,1000000),u3=rat(978155,1000000),A=sub(rat(1),eta),etaE=sub(eta,eta0),eu=expP(S);
function ck(x,name){if(x[0]<=0n)throw Error(name+" not strict "+x.map(String));return x[0].toString()}
const m=sub(b1,j0),z3=sub(b3,m),n=[m,z3,sub(b2,b3),sub(b1,b2)],E0=sub(A,v),E=[E0,sub(mul(A,u3),E0),mul(A,sub(u2,u3)),mul(A,sub(rat(1),u2))];
function H(k){let s=rat(0);for(let i=0;i<k;i++)s=add(s,mul(n[i],log(div(E[i],n[i]))));return sc(s,1,2)}
const H0=H(4),Htop2=H(3),req2=sc(LN2,32,16),ell=sub(b1,b2);
function Ugraph2(w){let b=b2,z=div(rat(1),b),S0=add(sqrt(mul(A,add(rat(16),mul(add(sc(tau,8),A),z)))),sqrt(div(mul(etaE,w),b))),L=sc(add(S0,sqrt(add(mul(S0,S0),mul(sc(eu,64),w)))),1,2);let main=mul(b,add(add(add(add(sub(log(L),rat(1)),div(S0,L)),div(mul(sc(eu,8),w),mul(L,L))),sc(log(b),-3,2)),log(A)));return add(main,sc(eta0,1,32))}
const Uold=Ugraph2(eta),Cbase=add(add(add(add(neg(L1),mul(ell,sc(LN2,2))),sc(eta0,1,32)),neg(mul(b2,log(div(A,b2))))),sub(add(H0,Htop2),req2)),C1=add(Uold,Cbase);
const a=div(eta0,p0),Delta=sub(sc(L1,2),mul(p0,log(div(p0,eta0)))),dev=mul(a,sqrt(sc(mul(p0,Delta),1,2)));
const c1=imin([eta0,add(mul(a,add(ell,sc(point(C1[1]),2))),dev)]);
const wcap=imin([eta,mul(add(sqrt(c1),sqrt(etaE)),add(sqrt(c1),sqrt(etaE)))]);
const Unew=Ugraph2(point(wcap[1])),Cnew=add(Unew,Cbase);
let checks={C1positive:ck(C1,"old angle positive"),Delta:ck(Delta,"skew slack positive"),energyReduced:ck(sub(eta,wcap),"W energy smaller"),exclusion:ck(neg(Cnew),"second transfer strict exclusion")};
function fmt(x){return x.map(String)}
console.log(JSON.stringify({scale:String(S),checks,H0:fmt(H0),Htop2:fmt(Htop2),Uold:fmt(Uold),Cbase:fmt(Cbase),C1:fmt(C1),a:fmt(a),Delta:fmt(Delta),dev:fmt(dev),cap0:fmt(c1),wcap:fmt(wcap),Unew:fmt(Unew),Cnew:fmt(Cnew),rawImprovement:fmt(sub(Uold,Unew))}));
