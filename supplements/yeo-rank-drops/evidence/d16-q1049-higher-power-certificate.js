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

const Q=1037,REQ=rat(Q*6931,256*10000)[0],J=4,EULER=rat(2719,1000);
const TN=rat(Q,1024),CN=rat(983,1000),RR=rat(261,400),CHI=add(rat(1),sc(LN2,32,Q)),A00=sub(rat(255),sc(LN2,8)),H4=sub(add(rat(272),sc(RR,255)),sc(LN2,4)),K4=add(RR,sc(LN2,16,Q)),E4=add(rat(1),RR);
function upperTimes(a,b){return b>=0n?ce(a[1]*b,S):ce(a[0]*b,S)}
function fU(b,e,t){
 let z=div(rat(1),b),sq=sqrt(z),lp=log(b),ee=sub(rat(1),e);
 let base_inner=add(add(log(add(rat(16),sq)),sc(lp,-5,2)),sc(log(ee),2))[1];
 let ub=upperTimes(b,base_inner);
 let ss=mul(ee,add(rat(256),mul(add(sc(t,32),ee),z)));
 if(ss[0]<=0n)return ub;
 let S0=add(sqrt(ss),mul(e,sq));if(S0[0]<=0n)return ub;
 let penalty=div(mul(sc(EULER,128),e),mul(S0,S0));
 let f2=add(add(add(log(S0),sc(lp,-5,2)),sc(log(ee),2)),penalty)[1];
 let L=point(sc(add(point(S0[1]),sqrt(add(mul(point(S0[1]),point(S0[1])),mul(sc(EULER,512),e)))),1,2)[1]);
 let better=add(add(add(add(log(L),sub(div(S0,L),rat(1))),div(mul(sc(EULER,128),e),mul(L,L))),sc(lp,-5,2)),sc(log(ee),2))[1];
 return min(min(ub,upperTimes(b,f2)),upperTimes(b,better));
}
function fF(b,e,t){
 let D=sub(add(sub(rat(1),e),b),sc(t,2));if(D[1]<=0n)return -100n*S;
 let tt=[max(0n,t[0]),max(0n,t[1])],ee=sub(rat(1),e);
 let ss=mul(ee,add(sub(rat(257),e),sc(tt,32))),S10=sqrt(ss),S1=add(S10,e);
 let c=div(add(div(mul(ee,add(sub(rat(1),e),sc(tt,32))),sc(S10,2)),sc(e,1,2)),S1);
 let L=add(sub(sc(log(S1),2),sc(c,2)),add(sc(log(ee),4),add(point(lnP(D[1])[1]),div(mul(EULER,e),ee))));
 let xp=ce(L[1],6n)-S;
 let ex=expP(xp)[1];return c[1]+3n*ex
}
function check(ok,msg){if(!ok)throw Error("coarse certificate: "+msg)}
check(18n*S<200n*3n**25n,"log tail");
let fac=1n;for(let i=2n;i<=17n;i++)fac*=i;
check(2n*S<fac,"exp tail");
check(LN2[0]>rat(6931,10000)[1],"ln2 lower");
check(expP(S)[1]<EULER[0],"Euler upper");
check(mul(CN,mul(LN2,sc(add(rat(1),rat(22480,1037000)),4)))[0]>rat(2783,1000)[1],"norm coeff"); check(REQ>rat(49,32)[1],"filtered derivative threshold");
const cc=rat(1,34),al=sub(log(rat(17)),cc);
function env(z){return add(cc,div(add(al,sc(log(z),5,2)),z))}
function der(z){return sub(sub(rat(5,2),al),sc(log(z),5,2))}
let zlo=rat(2,5),zhi=rat(2);
check(env(zlo)[1]<REQ && env(zhi)[1]<REQ && der(zlo)[0]>0n && der(zhi)[1]<0n,"rank domain");
let etacut=add(cc,sc(expP(sub(sc(add(al,sc(log(rat(4,5)),2)),2,5),rat(1))[1]),5,2));
check(etacut[1]<REQ,"eta cutoff");
function lpCheck(lines, b1,e,t){
 let A=sub(rat(1),e),B=sub(A,t);
 // lines consist of upper slope and offset for j0. j0=max allowable min(lines) is beneficial in all constraints.

 // Exact lower envelope: decreasing slopes, each new line eventually minimizes.
 let ss=lines.slice().sort((a,b)=>a[0]>b[0]?-1:a[0]<b[0]?1:a[1]<b[1]?-1:a[1]>b[1]?1:0),stack=[];
 for(let [aa,bb] of ss){
  if(stack.length&&stack.at(-1).aa===aa)continue;
  let n,d;
  while(stack.length){
   let prev=stack.at(-1); n=bb-prev.bb; d=prev.aa-aa;
   if(prev.d===0n||n*prev.d>prev.n*d)break;
   stack.pop();
  }
  if(!stack.length){n=0n;d=0n}
  stack.push({aa,bb,n,d});
 }
 for(let i=0;i<stack.length;i++){
  let {aa,bb,n,d}=stack[i],lo=d===0n?0n:max(0n,fl(n*S,d)),hi=A[1];
  if(i+1<stack.length){let p=stack[i+1];hi=min(hi,ce(p.n*S,p.d))}
  if(lo>hi)continue;

  let nv=sub(rat(1),mul(CHI,point(aa)))[0], nr=add(sub(sub(A,sc(LN2,8,256)),b1),mul(CHI,point(bb)))[1];
  let v4=sub(E4,mul(K4,point(aa)))[0],rhs4=add(sub(sub(sub(mul(E4,A),mul(RR,b1)),sc(LN2,4,256)),t),mul(K4,point(bb)))[1];
  // All rows [gCoeff,xCoeff,vCoeff,RHS] are fixed scale S.
  // Upper x: (rhs − gCoeff*g − vCoeff*v)/xCoeff.
  let upper=[[256n*S,S,S,A[1]],[272n*S,S/2n,S,B[1]],[H4[0],RR[0],v4,rhs4]];
  // Lower x: same quotient, from x>=0 and necessary characteristic inequalities.
  let lower=[[0n,S,0n,0n],[256n*TN[1],CN[1],aa,TN[0]-bb]];
  let L=[[-S,0n,0n],[A00[0],nv,nr]];
  // Require each lower <= each upper by exact positive cross multiplication.
  for(let [G,X,V,R] of upper)for(let [g,x,v,r] of lower)L.push([G*x-g*X,V*x-v*X,R*x-r*X]);
  // Eliminate g. For every upper-g and lower-g pair a_plus>0>a_minus,
  // multiply by (-a_minus) and a_plus then add.
  let P=[],M=[],L0=[];
  for(let row of L){if(row[0]>0n)P.push(row);else if(row[0]<0n)M.push(row);else L0.push([row[1],row[2]])}
  let ln=lo,ld=S,hn=hi,hd=S,feasible=true;
  function bound(b,c){
    if(b===0n){if(c<0n)feasible=false}
    else if(b>0n){if(c*hd<hn*b){hn=c;hd=b}}
    else {let n=-c,d=-b;if(n*ld>ln*d){ln=n;ld=d}}
    if(ln*hd>hn*ld)feasible=false;
  }
  for(let [b,c] of L0){bound(b,c);if(!feasible)break}
  if(feasible)for(let [a,b,c] of P){for(let [g,v,r] of M){bound((-g)*b+a*v,(-g)*c+a*r);if(!feasible)break}if(!feasible)break}
  if(feasible)return false; // interval not empty, outer box not pruned.

 }
 return true;
}
function fF0(b,e,t){
 let D=sub(add(sub(rat(1),e),b),sc(t,2));if(D[1]<=0n)return -100n*S;
 let tt=[max(0n,t[0]),max(0n,t[1])],A=sub(rat(1),e),z=div(rat(1),b);
 let S0=add(sqrt(mul(A,add(rat(256),mul(add(sc(tt,32),A),z)))),mul(e,sqrt(z)));
 let F=add(add(add(add(log(S0),sc(log(z),3)),sc(log(A),2)),sc(point(lnP(D[1])[1]),1,2)),div(mul(EULER,e),sc(A,2)));
 return upperTimes(b,F[1]);
}
const TANG=[];
for(let ii of [1,2,4,8,16])for(let vv of [0,1,2,4,8,14]){
 let mu=rat(ii,4),u0=rat(vv,20),a=sub(expP(mu[0]),rat(1)),D=add(rat(1),mul(a,u0));
 let sl=div(a,mul(mu,D)),c0=add(sub(log(D),rat(1)),div(rat(1),D));
 TANG.push({mu,sl,c0});
}
function test(box){
 let [b,e,t]=box;let U=fU(b,e,t);if(U<REQ)return 1;
 if(min(fF(b,e,t),fF0(b,e,t))<REQ)return 2;
 let A=sub(rat(1),e),k=div(b,A),delta=point(max(0n,U-REQ));
 let lines=[[k[1],sqrt(mul(b,delta))[1]],[0n,b[1]]];
 for(let {mu,sl,c0} of TANG)lines.push([mul(k,sl)[1],div(add(sc(delta,2),mul(b,c0)),mu)[1]]);
 if(lpCheck(lines,b,e,t))return 3;return -1;
}
function solve(limit=500000){let q=[[[rat(1,2)[0],rat(5,2)[1]],[0n,rat(1,5)[1]],[rat(-2)[0],rat(2)[1]]]],count=0,hist=Array(4).fill(0);while(q.length&&count<limit){let box=q.pop();count++;if(count%25000===0)console.log(JSON.stringify({count,hist,left:q.length}));let [b,e,t]=box;let cap=sqrt(mul(sub(rat(1),point(e[0])),point(b[1])))[1];t[0]=max(t[0],-cap);t[1]=min(t[1],cap);if(t[0]>t[1]){hist[0]++;continue}let tt=test(box);if(tt>=0){hist[tt]++;continue}let widths=box.map((x,i)=>(x[1]-x[0])*(i===1?2n:1n));let aa=widths.reduce((x,y)=>x>y?x:y),ia=widths.indexOf(aa);if(aa<1000n)throw Error("unresolved "+box.map(x=>x.map(String)));let m=fl(box[ia][0]+box[ia][1],2n),l=box.map(x=>[...x]),r=box.map(x=>[...x]);l[ia][1]=m;r[ia][0]=m;q.push(l,r);}
return {count,hist,left:q.length,pending:q.map(b=>b.map(x=>x.map(String)))};}
let result=solve(160000);console.log(JSON.stringify(result));check(result.left===0,"incomplete");
