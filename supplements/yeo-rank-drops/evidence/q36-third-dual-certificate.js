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
const REQ1=rat(36*6931,16*10000)[0],REQ2=rat(34*6931,16*10000)[0],EULER=rat(2719,1000);
function upperTimes(a,b){return b>=0n?ce(a[1]*b,S):ce(a[0]*b,S)}
function fU(j,b,e,t){
 let z=div(rat(1),b),sq=sqrt(z),lp=log(b),ee=sub(rat(1),e);
 let base_inner=add(add(log(add(rat(4),sq)),sc(lp,-(j+1),2)),sc(log(ee),j,2))[1];
 let ub=upperTimes(b,base_inner);
 let ss=mul(ee,add(rat(16),mul(add(scaleT(t),ee),z)));
 if(ss[0]<=0n)return ub;
 let S0=add(sqrt(ss),mul(e,sq));if(S0[0]<=0n)return ub;
 let penalty=div(mul(sc(EULER,8),e),mul(S0,S0));
 let f2=add(add(add(log(S0),sc(lp,-(j+1),2)),sc(log(ee),j,2)),penalty)[1];
 return min(ub,upperTimes(b,f2));
}
function scaleT(t){return sc(t,8)}
function fF(j,b,e,t){
 let D=sub(add(sub(rat(1),e),b),sc(t,2));if(D[1]<=0n)return -100n*S;
 let tt=[max(0n,t[0]),max(0n,t[1])],ee=sub(rat(1),e);
 let ss=mul(ee,add(sub(rat(17),e),scaleT(tt))),S10=sqrt(ss),S1=add(S10,e);
 let c=div(add(div(mul(ee,add(sub(rat(1),e),scaleT(tt))),sc(S10,2)),sc(e,1,2)),S1);
 let L=add(sub(sc(log(S1),2),sc(c,2)),add(sc(log(ee),j),add(point(lnP(D[1])[1]),div(mul(EULER,e),ee))));
 let xp=ce(L[1],BigInt(j+2))-S;
 let ex=expP(xp)[1];return c[1]+ce(BigInt(j+2)*ex,2n)
}
function test(box){
 let [b1,b2,e,t]=box;if(b2[0]>b1[1])return 0;
 let U1=fU(1,b1,e,t),U2=fU(2,b2,e,t);
 if(U1<REQ1)return 1;
 if(U2<REQ2)return 2;
 let umin=expP(fl((REQ2-U2)*S,b2[0]))[0],pmax=min(S,ce(b2[1]*S,b1[0]));
 umin=min(umin,S-1n); // conservative
 if(umin>pmax&&pmax>0n){
  let p=point(pmax),u=point(umin),onep=sub(rat(1),p),oneu=sub(rat(1),u);
  let kl=add(mul(p,log(div(p,u))),mul(onep,log(div(onep,oneu))))[0];kl=max(0n,kl);
  let loss=fl(b1[0]*kl,2n*S);if(U1-loss<REQ1)return 3;
 }


 const T=rat(9,8),C=rat(909,1000),E0=sub(rat(1),e);
 const U=sqrt(mul(b1,point(max(0n,U1-REQ1))));
 const chi=add(rat(1),sc(LN2,2,9)),A0=sub(rat(15),sc(LN2,4));
 const k=div(b1,E0),kv=sub(mul(chi,k),rat(1));
 const K0=sub(add(add(sub(b1,rat(1)),e),sc(LN2,1,4)),mul(chi,U));
 for(const nv of [0,1,2,4,8,16,32,64]){
  let nu=rat(nv,16); // multiples 1/16
  let Tprime=sub(T,sc(mul(A0,nu),1,16));
  let K=max(max(add(k,mul(kv,nu))[1],sc(add(sc(Tprime,2),C),1,3)[1]),max(C[1],sc(Tprime,4,5)[1]));
  let mu=t[0]>=0n?min(K,2n*(K-C[1])):max(0n,4n*(Tprime[1]-K));
  if(mu<0n||mu>K||sub(point(K),mul(kv,nu))[0]<k[1]||2n*K-mu<2n*C[1]||add(point(16n*K+4n*mu),mul(A0,nu))[0]<16n*T[1])continue;
  let dual=add(sub(sub(sub(mul(E0,point(K)),mul(point(mu),t)),mul(nu,K0)),T),U);
  if(dual[1]<0n)return 6;
 }

 if(fF(1,b1,e,t)<REQ1)return 4;
 if(fF(2,b2,e,t)<REQ2)return 5;
 return -1;
}
function clamp(box){let [b1,b2,e,t]=box;b1[0]=max(b1[0],b2[0]);b2[1]=min(b2[1],b1[1]);if(b1[0]>b1[1]||b2[0]>b2[1])return false;
 let maxT=sqrt(mul(sub(rat(1),point(e[0])),point(b2[1])))[1];t[0]=max(t[0],-maxT);t[1]=min(t[1],maxT);return box.every(x=>x[0]<=x[1]);
}
function solve(limit=1000000){let q=[[[rat(4,5)[0],rat(3)[1]],[rat(1,2)[0],rat(2)[1]],[0n,rat(14,100)[1]],[rat(-3,2)[0],rat(3,2)[1]]]],count=0,hist=Array(7).fill(0),w=[1n,1n,2n,1n],steps=0;while(q.length&&count<limit){let box=q.pop();count++;if(count%100000===0)console.log('PROGRESS '+JSON.stringify({count,hist,left:q.length,box:box.map(x=>x.map(String))}));if(!clamp(box)){hist[0]++;continue}let t=test(box);if(t>=0){hist[t]++;continue}let widths=box.map((x,i)=>(x[1]-x[0])*w[i]);let aa=widths.reduce((x,y)=>x>y?x:y),ia=widths.indexOf(aa);if(widths[ia]<1000n)return {fail:box.map(x=>x.map(String)),count,hist};let m=fl(box[ia][0]+box[ia][1],2n),l=box.map(x=>[...x]),r=box.map(x=>[...x]);l[ia][1]=m;r[ia][0]=m;q.push(l,r);steps++;}return{count,hist,left:q.length,steps,cache:lncache.size,example:q.at(-1)?.map(x=>x.map(String))}}


function check(ok,msg){if(!ok)throw Error("coarse certificate: "+msg)}
check(18n*S < 200n*3n**25n,"log tail");
let fac=1n;for(let i=2n;i<=17n;i++)fac*=i;
check(2n*S<fac,"exp tail");
check(909n*10211n*16n >=33n*4500n*1000n,"richer normalized c upper");
check(LN2[0]>rat(6931,10000)[1],"ln2 lower");
check(expP(S)[1]<rat(2719,1000)[0],"Euler upper");
for (let [j,zlo,zhi,req] of [[1,rat(1,3),rat(5,4),REQ1],[2,rat(1,2),rat(2),REQ2]]) {
 const c=rat(j+1,2),alpha=sub(log(rat(5)),rat(1,10));
 function env(z){return add(rat(1,10),div(add(alpha,mul(c,log(z))),z));}
 function der(z){return sub(sub(c,alpha),mul(c,log(z)));}
 check(env(zlo)[1]<req && env(zhi)[1]<req && der(zlo)[0]>0n && der(zhi)[1]<0n,"rank domain "+j);
}
const etaBound=add(rat(1,10),sc(expP(sub(sc(sub(log(rat(43,10)),rat(1,10)),2,3),rat(1))[1]),3,2));
check(etaBound[1]<REQ2,"eta cutoff");
check(rat(2)[1]<mul(rat(3,2),rat(3,2))[0],"trace cutoff");

const result=solve(1500000);
if (result.left !== 0 || result.fail || result.count !== 432501 || result.hist.join(',')!=='3,3247,24740,114516,545,505,72695' || result.steps !== 216250) throw Error(JSON.stringify(result));
console.log(JSON.stringify(result));
