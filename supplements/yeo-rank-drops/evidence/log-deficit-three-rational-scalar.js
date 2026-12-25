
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
const REQ1=rat(33*6931,16*10000)[0],REQ2=rat(31*6931,16*10000)[0],EULER=rat(2719,1000);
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

 let L=point(sc(add(point(S0[1]),sqrt(add(mul(point(S0[1]),point(S0[1])),mul(sc(EULER,64),e)))),1,2)[1]);
 let better=add(add(add(add(log(L),sub(div(S0,L),rat(1))),div(mul(sc(EULER,8),e),mul(L,L))),sc(lp,-(j+1),2)),sc(log(ee),j,2))[1];
 return min(min(ub,upperTimes(b,f2)),upperTimes(b,better));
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


const a=rat(1360,1000),D=rat(472,1000),c=sub(a,D),bs=[rat(213,1000),rat(17,1000),rat(20,1000)],q=[1,2,3];
function absI(z){if(z[0]>=0n)return z;if(z[1]<=0n)return neg(z);throw Error("root interval");}
function sdiv(x,y){if(y[0]>0n)return div(x,y);if(y[1]<0n)return neg(div(x,neg(y)));throw Error("zero divisor");}
function f(x,lo){let t=sub(sub(x,rat(1)),mul(lo?D:a,log(x)));for(let i=0;i<3;i++)t=sub(t,mul(bs[i],log(absI(sub(sc(x,q[i]),rat(1))))));return t;}
function df(x,lo){let t=sub(rat(1),div(lo?D:a,x));for(let i=0;i<3;i++)t=sub(t,sdiv(sc(bs[i],q[i]),sub(sc(x,q[i]),rat(1))));return t;}
let out=[];for(let [x,l,h,lo] of [[rat(275323,1000000),rat(0),rat(1,3),true],[rat(39551,100000),rat(1,3),rat(1,2),true],[rat(53554,100000),rat(1,2),rat(1),true],[rat(1866411,1000000),rat(1),rat(4),false]]){let u=f(x,lo),v=df(x,lo),m=min(add(u,mul(v,sub(l,x)))[0],add(u,mul(v,sub(h,x)))[0]);if(m<=0n)throw Error("tangent");out.push({x:x.map(String),m:String(m),d:v.map(String)});}
let tail=df(rat(4),false),B=bs.reduce(add,rat(0)),P=add(D,B),h2=sub(mul(P,LN2),rat(1,2)),h3=sub(mul(P,log(rat(3))),rat(2,3));
if(tail[0]<=0n||h2[0]<=0n||h3[0]<=0n||sub(D,B)[0]<=0n)throw Error("tail or charge");console.log(JSON.stringify({out,tail:tail.map(String),P:P.map(String),c:c.map(String),h2:h2.map(String),h3:h3.map(String)}));
