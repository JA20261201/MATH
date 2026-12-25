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

const b1=rat(1117421,1000000),b2=rat(1075409,1000000),b3=rat(1045990,1000000),eta=rat(48738,1000000),v=rat(506717,1000000),j0=rat(744826,1000000),u2=rat(985256,1000000),u3=rat(972023,1000000),p0=rat(78619,1000000),L1=rat(18941,1000000),A=sub(rat(1),eta),m=sub(b1,j0),z3=sub(b3,m);
const n=[m,z3,sub(b2,b3),sub(b1,b2),p0],E0=sub(A,v),E=[E0,sub(mul(A,u3),E0),mul(A,sub(u2,u3)),mul(A,sub(rat(1),u2)),rat(0)];
function ck(x,name){if(x[0]<=0n)throw Error(name+" not strict: "+x.map(String));return x[0].toString()}
let checks={};
const theta=div(add(add(add(eta,E[2]),E[3]),E[4]),add(add(n[2],n[3]),n[4]));
for(let i=0;i<2;i++)checks["pinned"+i]=ck(sub(div(E[i],n[i]),theta),"pinned");
for(let i=2;i<5;i++)checks["active"+i]=ck(sub(theta,div(E[i],n[i])),"active");
const y=[E[0],E[1],mul(n[2],theta),mul(n[3],theta),mul(n[4],theta)];
let water=rat(0);for(let i=0;i<5;i++)water=add(water,mul(n[i],log(div(n[i],y[i]))));
const alpha=[rat(5,6),rat(7,5),rat(2),rat(2),rat(2)];let tangent=neg(sc(eta,2));
for(let i=0;i<5;i++)tangent=add(tangent,sub(mul(n[i],add(rat(1),log(alpha[i]))),mul(alpha[i],E[i])));
const Imax=add(add(sc(L1,2),mul(sc(p0,4),LN2)),sc(eta,1,16));
let marginW=sub(water,Imax),marginT=sub(tangent,Imax);checks.waterMargin=ck(marginW,"water exclusion");checks.tangentMargin=ck(marginT,"tangent exclusion");
let etaMin=mul(p0,exp(neg(div(sc(L1,2),p0))));checks.skewActive=ck(sub(etaMin,y[4]),"skew floor exceeds water extra");
function fmt(x){return x.map(String)}
console.log(JSON.stringify({scale:String(S),checks,theta:fmt(theta),y:y.map(fmt),water:fmt(water),tangent:fmt(tangent),Imax:fmt(Imax),waterMargin:fmt(marginW),tangentMargin:fmt(marginT),etaMin:fmt(etaMin)}));
