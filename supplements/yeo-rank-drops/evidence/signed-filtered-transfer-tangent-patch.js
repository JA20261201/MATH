// Insert before test() (requires audited fixed-point primitives, scaleT(t)=8*t,
// EULER=rat(2719,1000), S=10^9). No other predicates changed.
// null means interval radicand enclosure not strictly positive: skip this bound.
// -100*S when D_hi<=0 is an impossible-positive-transfer marker, not a finite log-volume assertion.
// Both signs valid; use only as alternative upper bounds.
function fFSigned(j,b,e,t,eps){
 if(eps!==1&&eps!==-1)throw Error("signed filter epsilon");
 const A0=sub(rat(1),e),D=sub(add(A0,b),sc(t,2*eps));
 if(D[1]<=0n)return -100n*S;
 const D0=rat((4+eps)**2),B=sub(add(A0,scaleT(t)),sc(b,8*eps+1));
 // p=b anchor, independent of epsilon. Actual radicand strictly positive
 // over q33 compact domain; if interval lower fails, conservatively skip.
 const rad=mul(mul(A0,b),add(mul(rat(16),b),add(A0,scaleT(t))));
 if(rad[0]<=0n)return null;
 const H=sqrt(rad),rb=sqrt(b);
 const C1=add(div(mul(A0,add(sc(mul(D0,b),2),B)),sc(H,2)),div(e,sc(rb,2)));
 const C0=add(div(mul(mul(A0,B),b),sc(H,2)),sc(mul(e,rb),1,2));
 // Choose fixed L per interval box, not a function of hidden p.
 const anchor=div(add(H,mul(e,rb)),b);
 const Lopt=sc(add(point(anchor[1]),sqrt(add(mul(point(anchor[1]),point(anchor[1])),mul(sc(EULER,64),e)))),1,2)[1];
 let best=null;
 for(let L of [point(Lopt),rat(3),rat(7,2),rat(4),rat(9,2),rat(5)]){
  if(L[0]<=0n)continue;
  // Replace true D by its outward upper; this is intentional and remains fixed.
  const M=add(add(sub(add(log(L),div(C1,L)),rat(1)),div(mul(sc(EULER,8),e),mul(L,L))),add(sc(log(A0),j,2),sc(point(lnP(D[1])[1]),1,2)));
  const beta=rat(j+2,2),xp=sub(div(M,beta),rat(1));
  const pHi=expP(xp[1])[1],pLo=expP(xp[0])[0];
  let res=add(div(C0,L),mul(beta,point(pHi)))[1];
  // Optional endpoint because every maximizer of the upper function is >= actual b.
  if(pLo>=b[1])res=min(res,add(div(C0,L),mul(b,sub(M,mul(beta,log(b)))))[1]);
  best=best===null?res:min(best,res);
 }
 return best;
}
// In test(), after existing fF checks, add:
// for(let eps of [-1,1]){
//   let p1=fFSigned(1,b1,e,t,eps);if(p1!==null&&p1<REQ1)return 4;
//   let p2=fFSigned(2,b2,e,t,eps);if(p2!==null&&p2<REQ2)return 5;
// }
// Or apply only epsilon=-1 first for negative tau broad root.
// Source proof: ../Signed-Filtered-Transfer-Tangent.md.
// Exact point diagnostics used equivalent expP upper interval;
// point(pHi) has same upper as that code, only lower tighter; never use as lower.
