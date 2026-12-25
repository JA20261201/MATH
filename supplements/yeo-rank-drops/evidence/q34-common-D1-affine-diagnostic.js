let ENABLE_COMMON=true;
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
const REQ1=rat(34*6931,16*10000)[0],REQ2=rat(32*6931,16*10000)[0],EULER=rat(2719,1000);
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

const Q=34,TN=rat(34,32),CN=rat(897,1000),RR=rat(133,200),CHI=add(rat(1),sc(LN2,8,Q)),A00=sub(rat(15),sc(LN2,4)),H4=sub(add(rat(20),sc(RR,15)),sc(LN2,2)),K4=add(RR,sc(LN2,4,Q)),E4=add(rat(1),RR);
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

  const ell=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])],CHI2=add(rat(1),sc(LN2,8,32)),K42=add(RR,sc(LN2,4,32)),TN2=rat(32,32),CN2=rat(891,1000);
  let nv=sub(rat(1),mul(CHI,point(aa)))[0], nr=add(sub(sub(A,sc(LN2,1,4)),b1),mul(CHI,point(bb)))[1];
  let nv2=sub(rat(1),mul(CHI2,point(aa)))[0], nr2=sub(add(sub(sub(A,sc(LN2,1,4)),b1),mul(CHI2,point(bb))),mul(sc(LN2,8,32),ell))[1];
  let v4=sub(E4,mul(K4,point(aa)))[0],rhs4=add(sub(sub(sub(mul(E4,A),mul(RR,b1)),sc(LN2,1,8)),t),mul(K4,point(bb)))[1];
  let v42=sub(E4,mul(K42,point(aa)))[0],rhs42=sub(add(sub(sub(sub(mul(E4,A),mul(RR,b1)),sc(LN2,1,8)),t),mul(K42,point(bb))),mul(sc(LN2,4,32),ell))[1];
  // All rows [gCoeff,xCoeff,vCoeff,RHS] are fixed scale S.
  // Upper x: (rhs − gCoeff*g − vCoeff*v)/xCoeff.
  let upper=[[16n*S,S,S,A[1]],[20n*S,S/2n,S,B[1]],[H4[0],RR[0],v4,rhs4],[H4[0],RR[0],v42,rhs42]];

  // Correlated joint spectral-trace resource (ordinary proof: q34 joint scalar note).
  // Work in unnormalized natural-log coefficients, avoiding unnecessary divisions.
  // W_j = ln(2)*(q_j+4*4.909), F_j = 5+2*W_j/q_j.
  // (175-W_j)g + (9/4)x' + (10-F_j*aa)v
  // <= F_j*(bb-ell_j) - W_j/16 - 5*tau - 5*b_j + 10*A.
  for(let [qj,bj,ellj] of [[34,b1,rat(0)],[32,b2,ell]]){
   const Wj=mul(LN2,add(rat(qj),sc(rat(4909,1000),4)));
   const Fj=add(rat(5),sc(Wj,2,qj));
   const G=sub(rat(175),Wj),XC=rat(9,4),VC=sub(rat(10),mul(Fj,point(aa)));
   const RHS=add(sub(sub(sub(mul(Fj,sub(point(bb),ellj)),sc(Wj,1,16)),sc(t,5)),sc(bj,5)),sc(A,10));
   if(XC[0]<=0n||Fj[0]<=0n)throw Error("correlated row coefficient");
   upper.push([G[0],XC[0],VC[0],RHS[1]]);
  }
  // Lower x: same quotient, from x>=0 and necessary characteristic inequalities.
  let lower=[[0n,S,0n,0n],[16n*TN[1],CN[1],aa,TN[0]-bb],[16n*TN2[1],CN2[1],aa,TN2[0]+ell[0]-bb]];
  let L=[[-S,0n,0n],[A00[0],nv,nr],[A00[0],nv2,nr2]];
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
function entropyLines(b1,b2,e,U1,U2,umin,ucap,cD2,cD1,t){
 let A=sub(rat(1),e),k=div(b1,A),l=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])],delta=point(max(0n,U1-REQ1)),U0=sqrt(mul(b1,delta));
 let lines=[makeLine(k,U0),[0n,b1[1]]];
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

 // Independent nested discriminant rank2 resource (first factor is rank1 full nil AMGM).
 const altDelta=add(point(U2-cD2-REQ2),sc(mul(b2,log(uc)),1,2))[1];
 if(altDelta<0n)return {impossible:true};
 let Valt=[];
 for(let t of tang){
   let {mu,a,D,logD}=t,sl=div(a,mul(mu,D)),c0=add(sub(logD,rat(1)),div(rat(1),D));
   let Kv=sc(mul(k,sl),1,2),Kw=sc(mul(k2,sl),1,2);
   let Boff=add(sc(l,1,2),div(add(point(altDelta),sc(mul(add(b1,b2),c0),1,2)),mu));
   let kv=Kv[1],kw=Kw[1],bb=Boff[1];
   Valt.push([kv,kw,bb]);
   lines.push([kv+kw,bb]); // v1<=v
 }
 // Joint first entropy. Tangent at a feasible anchor based on approximate cumulative energy .3-.5.
 for(let t of joint){
  let {mu,lambda,a,B,u0}=t,D=add(add(rat(1),mul(a,u0)),mul(B,sub(rat(1),point(umin)))),logD=log(D);
  let c0=add(sub(logD,rat(1)),div(add(rat(1),mul(B,sub(rat(1),point(umin)))),D));
  lines.push(makeLine(div(mul(k,a),mul(mu,D)),div(add(sub(sc(delta,2),mul(lambda,l)),mul(b1,c0)),mu)));
 }

 // First unfiltered M rank+nil common-discriminant affine lower, independent of old U1 loss.
 if(ENABLE_COMMON&&b1[0]>=S){
  let umax=point(max(0n,min(S,S-t[0])));
  let U1raw=point(U1+cD1);
  for(let mv of [2,3,4,6]){
   const mu=rat(mv,4),lam=sub(expP(mu[0]),rat(1));
   const alph=sub(add(add(rat(1),log(b1)),mu),log(add(rat(1),mul(lam,umax))));
   const ap=point(max(0n,sub(sc(LN2,4),alph)[1]));
   for(let rho of [1,4,16,64]){
    const c=add(rat(1),log(rat(rho))),ac=div(ap,c),den=add(rat(2),sc(ac,2));
    for(let theta of [rat(2,5),rat(3,5)]){
     const D=add(rat(1),mul(lam,theta));
     const C0=add(sub(log(D),rat(1)),div(add(rat(1),mul(lam,e)),D));
     let lj=div(mu,den),lv=div(mul(b1,lam),mul(D,den));
     let l0=div(sub(sub(sub(mul(b1,log(b1)),mul(b1,C0)),sc(e,1,16)),sc(mul(ac,e),rho)),den);
     for(let tn of tang){
      let {mu:nu,a,D:DD,logD}=tn,cc=add(sub(logD,rat(1)),div(rat(1),DD));
      const nn=add(point(lj[0]),sc(nu,1,2));
      const sl=div(add(point(lv[1]),div(mul(b1,a),sc(mul(A,DD),2))),nn);
      const off=div(add(sub(sub(U1raw,point(REQ1)),point(l0[0])),sc(mul(b1,cc),1,2)),nn);
      lines.push(makeLine(sl,off));
     }
    }
   }
  }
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


// Structural kernel discriminant lower on ln D1/R, d=4; only unfiltered j=1.
function kernelDiscriminantLoss(b1,e){
 const lb=log(b1),a=sub(sub(sc(LN2,4),rat(1)),lb); // 2 ln4 - 1 - ln b1, >0 on b1<=3
 if(a[0]<=0n)return 0n; // safe fallback outside proof domain
 const base=mul(b1,lb); // convex r_M ln r_M tangent
 let best=0n;
 for(let rho of [1,2,4,8,16,32,64,128,256,512]){
  const c=add(rat(1),log(rat(rho))); // 1+ln rho > 0
  const num=sub(sub(base,sc(e,1,16)),div(sc(mul(a,e),rho),c));
  const den=add(rat(2),div(sc(a,2),c));
  best=max(best,div(num,den)[0]); // rigorous lower over whole box
 }
 return best;
}


function nestedDiscriminantLoss2(b1,b2,e,cD1){
 const A=sub(rat(1),e),ell=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])];
 // c2 = L1 - ell*ln4 - eta/32 - .5*b1*ln(A/b1)+.5*b2*ln(A/b2)
 const val=add(sub(sub(sub(point(cD1),mul(sc(LN2,2),ell)),sc(e,1,32)),sc(mul(b1,log(div(A,b1))),1,2)),sc(mul(b2,log(div(A,b2))),1,2));
 return val[0];
}

function test(box){
 let [b1,b2,e,t]=box;if(b2[0]>b1[1])return 0;
 let cD1=kernelDiscriminantLoss(b1,e),cD2=nestedDiscriminantLoss2(b1,b2,e,cD1);
 let U1=fU(1,b1,e,t)-cD1,U2=fU(2,b2,e,t);
 if(U1<REQ1)return 1;
 if(U2<REQ2||U2-cD2<REQ2)return 2;
 let umin=expP(fl((REQ2-U2)*S,b2[0]))[0],pmax=min(S,ce(b2[1]*S,b1[0]));
 let uminAlt=expP(fl(2n*(REQ2-U2+cD2)*S,b2[0]))[0];
 umin=min(max(umin,uminAlt),S-1n); // conservative
 if(umin>pmax&&pmax>0n){
  let p=point(pmax),u=point(umin),onep=sub(rat(1),p),oneu=sub(rat(1),u);
  let kl=add(mul(p,log(div(p,u))),mul(onep,log(div(onep,oneu))))[0];kl=max(0n,kl);
  let loss=fl(b1[0]*kl,2n*S);if(U1-loss<REQ1)return 3;
 }


 const T=rat(34,32),C=rat(897,1000),E0=sub(rat(1),e);
 const U=sqrt(mul(b1,point(max(0n,U1-REQ1))));
 const chi=add(rat(1),sc(LN2,8,34)),A0=sub(rat(15),sc(LN2,4));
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
 let L=entropyLines(b1,b2,e,U1,U2,umin,ucap,cD2,cD1,t);
 if(L.impossible)return 7;
 if(lpCheck(L.preliminary,b1,b2,e,t))return 8;
 if(lpCheck(L.more(),b1,b2,e,t))return 9;
 return -1;
}
function clamp(box){let [b1,b2,e,t]=box;b1[0]=max(b1[0],b2[0]);b2[1]=min(b2[1],b1[1]);if(b1[0]>b1[1]||b2[0]>b2[1])return false;
 let maxT=sqrt(mul(sub(rat(1),point(e[0])),point(b2[1])))[1];t[0]=max(t[0],-maxT);t[1]=min(t[1],maxT);return box.every(x=>x[0]<=x[1]);
}
function solve(limit=2000000){let q=[[[rat(7,10)[0],S],[rat(9,20)[0],S],[0n,rat(1,4)[1]],[-S,S]]],count=0,hist=Array(10).fill(0),w=[1n,1n,2n,1n],steps=0;while(q.length&&count<limit){let box=q.pop();count++;if(count%25000===0)console.log('PROGRESS '+JSON.stringify({countBefore:count-1,hist,left:q.length+1,steps,pending:[...q,box].map(b=>b.map(x=>x.map(String)))}));if(!clamp(box)){hist[0]++;continue}let t=test(box);if(t>=0){hist[t]++;continue}let widths=box.map((x,i)=>(x[1]-x[0])*w[i]);let aa=widths.reduce((x,y)=>x>y?x:y),ia=widths.indexOf(aa);if(widths[ia]<1000n)return {fail:box.map(x=>x.map(String)),count,hist};let m=fl(box[ia][0]+box[ia][1],2n),l=box.map(x=>[...x]),r=box.map(x=>[...x]);l[ia][1]=m;r[ia][0]=m;q.push(l,r);steps++;}return{count,hist,left:q.length,steps,cache:lncache.size,pending:q.map(b=>b.map(x=>x.map(String)))}}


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
const etaBound=add(rat(1,10),sc(expP(sub(sc(sub(log(rat(15,4)),rat(1,10)),2,3),rat(1))[1]),3,2));
check(etaBound[1]<REQ2,"eta cutoff");
check(rat(2)[1]<mul(rat(3,2),rat(3,2))[0],"trace cutoff");


let seed=314159;
function rnd(){return ((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)}
const cases=[[1117421000n,1075409000n,48738000n,214839000n]];
for(let i=0;i<800;i++){const b=1+.27*rnd(),b2=.9+(b-.9)*rnd(),e=.005+.1*rnd(),t=.1+.25*rnd();cases.push([b,b2,e,t].map(z=>BigInt(Math.round(z*1e9))))}
let oldSurvivors=0,newSurvivors=0,additional=[],lost=[],evaluated=0;
for(const p of cases){
 let box=p.map(point);if(!clamp(box))continue;evaluated++;
 ENABLE_COMMON=false;let old=test(box);
 ENABLE_COMMON=true;let fresh=test(box);
 if(old<0)oldSurvivors++;
 if(fresh<0)newSurvivors++;
 if(old<0&&fresh>=0)additional.push({point:p.map(String),reason:fresh});
 if(old>=0&&fresh<0)lost.push(p.map(String));
}
if(lost.length||oldSurvivors!==141||newSurvivors!==110)throw Error("diagnostic mismatch");
console.log(JSON.stringify({seed:314159,requested:cases.length,evaluated,oldSurvivors,newSurvivors,additional,lost},null,2));
