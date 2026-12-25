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

const Q=Q1,TN=rat(Q1,32),CN=rat(897,1000),RR=rat(133,200),CHI=add(rat(1),sc(LN2,8,Q)),A00=sub(rat(15),sc(LN2,4)),H4=sub(add(rat(20),sc(RR,15)),sc(LN2,2)),K4=add(RR,sc(LN2,4,Q)),E4=add(rat(1),RR);
function lpCheck(lines, b1,b2,e,t){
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

  const ell=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])],CHI2=add(rat(1),sc(LN2,8,Q2)),K42=add(RR,sc(LN2,4,Q2)),TN2=rat(Q2,32),CN2=rat(891,1000);
  let nv=sub(rat(1),mul(CHI,point(aa)))[0], nr=add(sub(sub(A,sc(LN2,1,4)),b1),mul(CHI,point(bb)))[1];
  let nv2=sub(rat(1),mul(CHI2,point(aa)))[0], nr2=sub(add(sub(sub(A,sc(LN2,1,4)),b1),mul(CHI2,point(bb))),mul(sc(LN2,8,Q2),ell))[1];
  let v4=sub(E4,mul(K4,point(aa)))[0],rhs4=add(sub(sub(sub(mul(E4,A),mul(RR,b1)),sc(LN2,1,8)),t),mul(K4,point(bb)))[1];
  let v42=sub(E4,mul(K42,point(aa)))[0],rhs42=sub(add(sub(sub(sub(mul(E4,A),mul(RR,b1)),sc(LN2,1,8)),t),mul(K42,point(bb))),mul(sc(LN2,4,Q2),ell))[1];
  // All rows [gCoeff,xCoeff,vCoeff,RHS] are fixed scale S.
  // Upper x: (rhs − gCoeff*g − vCoeff*v)/xCoeff.
  let upper=[[16n*S,S,S,A[1]],[20n*S,S/2n,S,B[1]],[H4[0],RR[0],v4,rhs4],[H4[0],RR[0],v42,rhs42]];

  // Correlated joint spectral-trace resource (ordinary proof: q34 joint scalar note).
  // Work in unnormalized natural-log coefficients, avoiding unnecessary divisions.
  // W_j = ln(2)*(q_j+4*4.909), F_j = 5+2*W_j/q_j.
  // (175-W_j)g + (9/4)x' + (10-F_j*aa)v
  // <= F_j*(bb-ell_j) - W_j/16 - 5*tau - 5*b_j + 10*A.
  for(let [qj,bj,ellj] of [[Q1,b1,rat(0)],[Q2,b2,ell]]){
   const Wj=mul(LN2,add(rat(qj),sc(rat(4909,1000),4)));
   const Fj=add(rat(5),sc(Wj,2,qj));
   const G=sub(rat(175),Wj),XC=rat(9,4),VC=sub(rat(10),mul(Fj,point(aa)));
   const RHS=add(sub(sub(sub(mul(Fj,sub(point(bb),ellj)),sc(Wj,1,16)),sc(t,5)),sc(bj,5)),sc(A,10));
   if(XC[0]<=0n||Fj[0]<=0n)throw Error("correlated row coefficient");
   upper.push([G[0],XC[0],VC[0],RHS[1]]);
  }

  // Lower x: same quotient, from x>=0 and necessary characteristic inequalities.
  let lower=[[0n,S,0n,0n],[16n*TN[1],CN[1],aa,TN[0]-bb],[16n*TN2[1],CN2[1],aa,TN2[0]+ell[0]-bb]];
  let L=[[-S,0n,0n],[rat(13186,1000)[0],0n,S-b1[0]+rat(1814,1000000)[1]],[A00[0],nv,nr],[A00[0],nv2,nr2],[-S/2n,S-aa,bb-S/32n],[-1712n*S,850n*S-928n*aa,928n*bb-107n*S]];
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
function KL(p,u){let op=sub(rat(1),p),ou=sub(rat(1),u);if(p[0]<=0n||op[0]<=0n||u[0]<=0n||ou[0]<=0n)return [0n,100n*S];return add(mul(p,log(div(p,u))),mul(op,log(div(op,ou))));}
function uUpper(b1,b2,U1){
 let pmax=min(S,ce(b2[1]*S,b1[0]));if(pmax===S)return S;
 let del=max(0n,U1-REQ1),cap=min(S,pmax+sqrt(div(point(del),b1))[1]);
 if(cap===pmax)return cap;
 let lo=pmax,hi=cap;let bp=sc(div(point(del),b1),2)[1];
 for(let i=0;i<8;i++){
  let m=fl(lo+hi,2n);if(m<=pmax||m>=S)break;
  if(KL(point(pmax),point(m))[0]>bp)hi=m;else lo=m;
 }
 return hi;
}
function makeLine(slope,off){return [slope[1],off[1]]}
// log-tangent parameters chosen rationally. All logs and exponentials are exact enclosures.
let tang=[];
for(let ii of [2,3,4,5])for(let vv of [3,4,5]){
 let mu=rat(ii,4),u0=rat(vv,10),a=sub(expP(mu[0]),rat(1)),D=add(rat(1),mul(a,u0));
 tang.push({mu,a,D,logD:log(D)});
}
let joint=[];
for(let ii of [2,3,4])for(let jj of [1,2])for(let vv of [3,4,5]){
 let mu=rat(ii,4),lambda=rat(jj,2),a=sub(expP(mu[0]),rat(1)),B=mul(expP(mu[0]),sub(expP(lambda[0]),rat(1))),u0=rat(vv,10);
 joint.push({mu,lambda,a,B,u0});
}
function entropyLines(b1,b2,e,U1,U2,umin,ucap){
 let A=sub(rat(1),e),k=div(b1,A),l=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])],delta=point(max(0n,U1-REQ1)),U0=sqrt(mul(b1,delta));
 let lines=[makeLine(k,U0),[0n,b1[1]],[S,div(add(sub(rat(1),b1),rat(5842,1000000)),rat(3,2))[1]]];
 let uc=point(ucap),D2=add(point(U2-REQ2),mul(b2,log(uc)))[1];
 if(D2<0n)return {impossible:true};
 let den=mul(A,uc),k2=div(b2,den),off2=add(l,sqrt(mul(b2,point(D2))));
 let V1=[makeLine(k2,off2)],Vmix=[];lines.push(V1[0]);
 // Both quotient-chain factors pay nil entropy. Independent upper line.
 lines.push(makeLine(k2,add(l,sqrt(mul(b2,sc(point(D2),1,2))))));
 for(let t of tang){
  let {mu,a,D,logD}=t,sl=div(a,mul(mu,D)),c0=add(sub(logD,rat(1)),div(rat(1),D));
  lines.push(makeLine(mul(k,sl),div(add(sc(delta,2),mul(b1,c0)),mu)));
  let ll=makeLine(mul(k2,sl),add(l,div(add(point(2n*D2),mul(b2,c0)),mu)));lines.push(ll);V1.push(ll);
  let lm=makeLine(sc(mul(k2,sl),1,2),add(l,div(add(point(D2),mul(b2,c0)),mu)));
  Vmix.push(lm);lines.push([2n*lm[0],lm[1]]);
 }
 // Joint first entropy. Tangent at a feasible anchor based on approximate cumulative energy .3-.5.
 for(let t of joint){
  let {mu,lambda,a,B,u0}=t,D=add(add(rat(1),mul(a,u0)),mul(B,sub(rat(1),point(umin)))),logD=log(D);
  let c0=add(sub(logD,rat(1)),div(add(rat(1),mul(B,sub(rat(1),point(umin)))),D));
  lines.push(makeLine(div(mul(k,a),mul(mu,D)),div(add(sub(sc(delta,2),mul(lambda,l)),mul(b1,c0)),mu)));
 }
 let preliminary=lines.slice();
 function more(){
  // v1 lower (j0−B2)/K2; use a small deterministic selection of valid upper slopes and offsets.
  for(let [K2,B2] of [V1[0],V1[2],V1[5],V1[8],V1[11]])for(let t of joint){
   if(K2<=0n)continue;
   let {mu,lambda,a,B,u0}=t;
   // tangent anchor uses v/A=u0, (v−v1)/A=.05, any positive anchor is valid.
   let D=add(add(rat(1),mul(a,u0)),sc(B,1,20)),dA=mul(D,A);
   let cB=div(B,mul(point(K2),dA)),M=add(mu,mul(b1,cB));
   let C0=add(sub(log(D),rat(1)),add(div(rat(1),D),mul(cB,point(B2))));
   let sl=div(mul(k,add(a,B)),mul(D,M));
   let of=div(add(sub(sc(delta,2),mul(lambda,l)),mul(b1,C0)),M);
   lines.push(makeLine(sl,of));
  }

  // Mixed quotient pair gives j0<=B2+K2(v+v1), hence v1>=(j0−B2)/K2−v.
  for(let [K2,B2] of [Vmix[1],Vmix[4],Vmix[7],Vmix[10]])for(let t of joint){
   if(K2<=0n)continue;
   let {mu,lambda,a,B,u0}=t;
   let D=add(add(rat(1),mul(a,u0)),sc(B,1,20)),dA=mul(D,A);
   let cB=div(B,mul(point(K2),dA)),M=add(mu,mul(b1,cB));
   let C0=add(sub(log(D),rat(1)),add(div(rat(1),D),mul(cB,point(B2))));
   let sl=div(mul(k,add(a,sc(B,2))),mul(D,M));
   let of=div(add(sub(sc(delta,2),mul(lambda,l)),mul(b1,C0)),M);
   lines.push(makeLine(sl,of));
  }
  return lines;
 }
 return {preliminary,more};
}

function directLower(b,e,cap=rat(1)){
 let lo=0n;
 if(b[0]>=cap[1]&&cap[1]>0n){
  lo=max(lo,sc(mul(point(b[0]),log(div(point(b[0]),point(cap[1])))),1,2)[0]);
  lo=max(lo,mul(LN2,sub(point(b[0]),point(cap[1])))[0]);
 }
 for(let v of [65,75,85,90,95,100,110,120,140,160]){
  const L=rat(v,100),coef=sub(rat(1),log(L));
  const g=sub(sub(mul(b,coef),div(cap,L)),div(mul(sc(EULER,8),e),mul(L,L)));
  lo=max(lo,g[0]);
 }
 return lo;
}
const RHO=sc(add(rat(1),LN2),1,2);
function weightedReverse(b,ellHi,A2,terminal){
 const delta=b[0]-A2[1];if(delta<=0n)return 0n;
 let acc=rat(0),p=rat(1),best=0n;
 const maxN=ellHi>0n?min(24n,fl(delta,ellHi)+2n):24n;
 for(let k=1n;k<=maxN;k++){
  acc=add(acc,mul(p,mul(LN2,point(delta-k*ellHi))));
  p=mul(p,RHO);
  const end=b[0]-k*ellHi-terminal[1];
  const term=end>0n?mul(p,mul(LN2,point(end))):rat(0);
  best=max(best,add(acc,term)[0]);
 }
 return best;
}
function propagateLower(b,e,ellHi,A2=sub(rat(1),e),terminal=rat(1)){
 // For every n>=0, use n reverse lattice steps, D_{j+n}>=1, and rank concavity.
 // Each cost is >= (b_i - (1-eta))/2 (t ln(t)>=t-1).
 const delta=b[0]-A2[1];
 if(delta<=0n)return 0n;
 if(ellHi===0n)return 1000n*S; // positive rank surplus on a fixed-rank plateau impossible
 const n=fl(delta,ellHi);
 let best=0n;
 for(let k of [max(0n,n-2n),max(0n,n-1n),n,n+1n]){
  if(k===0n)continue; // terminal top-r2 cap only when at least one reverse step
  const end=b[0]-k*ellHi;
  let term=0n;
  if(end>terminal[1]) term=mul(LN2,point(end-terminal[1]))[0];
  const ans=fl(2n*k*delta-k*(k+1n)*ellHi,4n)+term;
  best=max(best,ans);
 }
 return max(best,weightedReverse(b,ellHi,A2,terminal));
}
function splitDL1(b1,b2,e,U2){
 if(U2<REQ2)return 1000n*S;
 const pmax=min(S,ce(b2[1]*S,b1[0]));
 if(pmax<=0n || pmax>=S)return 0n;
 const umin=min(S-1n,expP(fl((REQ2-U2)*S,b2[0]))[0]);
 const qlo=fl((S-e[1])*umin,S);
 if(qlo<=pmax || qlo>=S)return 0n;
 const p=point(pmax),q=point(qlo);
 const kl=max(0n,KL(p,q)[0]);
 let base=sc(mul(point(b1[0]),log(point(b1[0]))),1,2)[0];
 return max(0n,base+fl(b1[0]*kl,2n*S));
}
function test(box){
 let [b1,b2,e,t]=box;if(b2[0]>b1[1])return 0;
 let U1=fU(1,b1,e,t),U2=fU(2,b2,e,t); const rawU1=U1,rawU2=U2;
 const ellHi=max(0n,b1[1]-b2[0]),D2=max(directLower(b2,e),propagateLower(b2,e,ellHi)),H2=sc(mul(b2,log(div(sub(rat(1),e),b2))),1,2)[1];
 const D1=max(max(directLower(b1,e),propagateLower(b1,e,ellHi)),D2-H2);
 U1-=D1;U2-=D2;
 for(let k=0;k<3;k++){
  if(U1<REQ1)return 1;
  if(U2<REQ2)return 2;
  const uc=uUpper(b1,b2,U1); if(uc<=0n)return 7;
  const A2=mul(sub(rat(1),e),point(uc));
  // A2+eta_E <= (1-eta)*uc+eta <= uc+(1-uc)*eta_hi.
  const total=add(point(uc),mul(sub(rat(1),point(uc)),e));
  const d2=max(D2,max(directLower(b2,e,total),propagateLower(b2,e,ellHi,A2,total)));
  const h2=sc(mul(b2,log(div(A2,b2))),1,2)[1];
  const d1=max(max(D1,splitDL1(b1,b2,e,min(U2,rawU2-d2))),max(d2-h2,propagateLower(b1,e,ellHi,A2,total)));
  const a=rawU1-d1,c=rawU2-d2;
  if(a>=U1&&c>=U2)break;
  U1=min(U1,a);U2=min(U2,c);
 }
 if(U1<REQ1)return 1;
 if(U2<REQ2)return 2;
 // Separate exact entropy slack from λ_j>=−e_j in near-reducing case.
 const SL1=add(sc(mul(b1,log(div(sub(rat(1),e),b1))),1,2),rat(1418,1000000))[1],SL2=add(mul(b2,log(div(sub(rat(1),e),b2))),rat(4234,1000000))[1];
 if(SL1<0n||SL2<0n)return 1;
 U1=min(U1,REQ1+SL1); U2=min(U2,REQ2+SL2);
 let umin=expP(fl((REQ2-U2)*S,b2[0]))[0],pmax=min(S,ce(b2[1]*S,b1[0]));
 umin=min(umin,S-1n); // conservative
 if(umin>pmax&&pmax>0n){
  let p=point(pmax),u=point(umin),onep=sub(rat(1),p),oneu=sub(rat(1),u);
  let kl=add(mul(p,log(div(p,u))),mul(onep,log(div(onep,oneu))))[0];kl=max(0n,kl);
  let loss=fl(b1[0]*kl,2n*S);if(U1-loss<REQ1)return 3;
 }


 const T=rat(Q1,32),C=rat(897,1000),E0=sub(rat(1),e);
 const U=sqrt(mul(b1,point(max(0n,U1-REQ1))));
 const chi=add(rat(1),sc(LN2,8,Q1)),A0=sub(rat(15),sc(LN2,4));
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
 let ucap=uUpper(b1,b2,U1);if(ucap<umin)return 7;
 let L=entropyLines(b1,b2,e,U1,U2,umin,ucap);
 if(L.impossible)return 7;
 if(lpCheck(L.preliminary,b1,b2,e,t))return 8;
 if(lpCheck(L.more(),b1,b2,e,t))return 9;
 return -1;
}
function clamp(box){let [b1,b2,e,t]=box;b1[0]=max(b1[0],b2[0]);b2[1]=min(b2[1],b1[1]);if(b1[0]>b1[1]||b2[0]>b2[1])return false;
 let maxT=sqrt(mul(sub(rat(1),point(e[0])),point(b2[1])))[1];t[0]=max(t[0],-maxT);t[1]=min(t[1],maxT);return box.every(x=>x[0]<=x[1]);
}

function solve(limit=10000,init=null){
 let q=init?init.pending.map(b=>b.map(x=>x.map(BigInt))):[[[rat(7,10)[0],rat(481,500)[1]],[rat(9,20)[0],rat(481,500)[1]],[0n,rat(1,1000)[1]],[-S,S]]],
 count=init?init.count:0,hist=init?init.hist.slice():Array(10).fill(0),w=[1n,1n,2n,1n],steps=init?init.steps:0;
 while(q.length&&count<limit){let box=q.pop();count++;if(!clamp(box)){hist[0]++;continue}let t=test(box);if(t>=0){hist[t]++;continue}
 let widths=box.map((x,i)=>(x[1]-x[0])*w[i]),aa=widths.reduce((x,y)=>x>y?x:y),ia=widths.indexOf(aa);
 if(widths[ia]<1000n)return {fail:box.map(x=>x.map(String)),count,hist,pending:q.map(b=>b.map(x=>x.map(String))),steps};
 let m=fl(box[ia][0]+box[ia][1],2n),l=box.map(x=>[...x]),r=box.map(x=>[...x]);l[ia][1]=m;r[ia][0]=m;q.push(l,r);steps++;
 }
 let result={count,hist,left:q.length,steps,cache:lncache.size,pending:q.map(b=>b.map(x=>x.map(String)))};
 check(hist.reduce((a,b)=>a+b,0)+steps===count,"count conservation");
 check(steps+1===hist.reduce((a,b)=>a+b,0)+q.length,"forest conservation");
 return result
}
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
const etaBound=add(rat(1,10),sc(expP(sub(sc(sub(log(rat(7,2)),rat(1,10)),2,3),rat(1))[1]),3,2));
check(etaBound[1]<REQ2,"eta cutoff");
check(rat(2)[1]<mul(rat(3,2),rat(3,2))[0],"trace cutoff");




// Independent outward checks on the near-reducing analytic error allowances.
const eps=rat(1,1000),err1=rat(1418,1000000),err2=rat(4234,1000000),errC=rat(5842,1000000);
const l1err=add(sc(mul(eps,LN2),2),sc(eps,1,32));
const l2err=add(add(sc(mul(eps,LN2),4),sc(eps,1,16)),sc(sqrt(sc(eps,2)),1,32));
check(l1err[1]<err1[0]&&l2err[1]<err2[0],"pdet graph allowances");
const coeffE=add(mul(rat(65,100),rat(16,225)),rat(52,150));
check(coeffE[1]<rat(393,1000)[0]&&rat(65,1500)[1]<rat(393,1000)[0],"signed deficit cross coefficient");
const cerr=add(add(mul(rat(26,10),err1),mul(rat(65,100),mul(eps,log(rat(15))))),mul(rat(393,1000),eps));
check(cerr[1]<errC[0],"signed deficit allowance");
check(div(add(sub(rat(1),rat(481,500)),errC),rat(3,2))[1]<sub(rat(1,32),div(add(sub(rat(1),rat(481,500)),rat(1814,1000000)),rat(26372,1000)))[0],"analytic high rank cutoff");
const result=solve(30000);
check(result.left===0&&!result.fail,"full near-reducing q33 forest");


check(result.count===877&&result.steps===438&&JSON.stringify(result.hist)===JSON.stringify([0,134,0,0,14,0,107,0,184,0]),"exact expected receipt");
console.log(JSON.stringify(result));
