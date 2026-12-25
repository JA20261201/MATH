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

const b=rat(1092,1000), z=rat(671,1000), u=rat(5004,10000), aa=[rat(9881046,10000000),rat(9881046,10000000),rat(9885046,10000000)],cc=[rat(5,10),rat(4883,10000),rat(4671,10000)];
const mz=sub(b,z);
let basic=sc(add(mul(z,log(div(z,u))),mul(mz,log(div(mz,sub(rat(1),u))))),3,2);
let mixed=rat(0),der=rat(3),checks=[];
for(let i=0;i<3;i++){let ac=sub(aa[i],cc[i]);mixed=add(mixed,add(mul(z,log(div(z,cc[i]))),mul(mz,log(div(mz,ac)))));der=add(der,log(div(mz,ac)));checks.push(sub(div(z,b),div(cc[i],aa[i])));}
mixed=sc(mixed,1,2);
let d0=rat(158,1000),rho=rat(64),eta=rat(4,10000),log4=log(rat(4)),Lrho=add(rat(1),log(rho));let penalty=div(sub(sub(mixed,sc(eta,1,16)),div(mul(mul(sc(log4,2),eta),rho),Lrho)),add(rat(2),div(sc(log4,4),Lrho)));
if(basic[0]<=187000000n||mixed[0]<=214500000n||der[0]<=2466000000n||checks.some(x=>x[0]<=0n)||penalty[0]<=0n)throw Error("certificate");
console.log(JSON.stringify({scale:String(S),basic:basic.map(String),mixed:mixed.map(String),der:der.map(String),active:checks.map(x=>x.map(String)),penalty:penalty.map(String),basicGain:sub(basic,d0).map(String),mixedGain:sub(mixed,d0).map(String)}));
