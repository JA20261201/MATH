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
const Q1=33,Q2=Q1-2; const REQ1=rat(Q1*6931,16*10000)[0],REQ2=rat(Q2*6931,16*10000)[0],EULER=rat(2719,1000);
function check(ok,msg){if(!ok)throw Error("coarse certificate: "+msg)}
check(18n*S < 200n*3n**25n,"log tail");
let fac=1n;for(let i=2n;i<=17n;i++)fac*=i;
check(2n*S<fac,"exp tail");
check(897n* (2n*35n*50n+8n*69n) *6931n >1439n*35n*50n*10000n,"normalized spectral c upper");
check(891n*(2n*33n*50n+8n*69n)*6931n >1439n*33n*50n*10000n,"j2 normalized spectral coefficient upper");
check(441n*1284n*25n>94n*500n*275n,"exceptional Delta2>.9");
check(9n*1000n*250n*133n>10n*891n*3n*200n,"exceptional Delta2>C2p/r");
check(LN2[0]>rat(6931,10000)[1],"ln2 lower");
check(expP(S)[1]<rat(2719,1000)[0],"Euler upper");
for (let [j,zlo,zhi,req] of [[1,rat(1,3),rat(10,7),REQ1],[2,rat(1,2),rat(20,9),REQ2]]) {
 const c=rat(j+1,2),alpha=sub(log(rat(5)),rat(1,10));
 function env(z){return add(rat(1,10),div(add(alpha,mul(c,log(z))),z));}
 function der(z){return sub(sub(c,alpha),mul(c,log(z)));}
 check(env(zlo)[1]<req && env(zhi)[1]<req && der(zlo)[0]>0n && der(zhi)[1]<0n,"rank domain "+j);
}
const etaBound=add(rat(1,10),sc(expP(sub(sc(sub(log(rat(37,10)),rat(1,10)),2,3),rat(1))[1]),3,2));
check(etaBound[1]<REQ2,"eta cutoff");
const phiBounds=[];
for(const [j,b,req] of [[1,rat(73,50),REQ1],[2,rat(13,10),REQ2]]){
 const c=rat(j+1,2),z=div(rat(1),b);
 const v=sub(sub(mul(b,log(add(rat(4),sqrt(z)))),mul(sc(b,j+1,2),log(b))),mul(LN2,sub(b,rat(1))));
 const derivative=sub(sub(log(rat(5)),mul(c,add(log(b),rat(1)))),LN2);
 check(v[1]<req && derivative[1]<0n,"direct rank cutoff");phiBounds.push(String(v[1]));
}
check(rat(13,10)[1]<mul(rat(23,20),rat(23,20))[0],"trace cutoff");



console.log(JSON.stringify({q:Q1,q2:Q2,req1:String(REQ1),req2:String(REQ2),etaUpper:String(etaBound[1]),phiBounds,pass:true}));
