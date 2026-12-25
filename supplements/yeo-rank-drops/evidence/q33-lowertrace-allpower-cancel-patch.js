// Exact optional affine patch against strong12 q33 source. No full replay.
// Requires existing fixed-point primitives, Q1=33,Q2=31, REQ2, S.
// Proofs: ../Lower-Trace-Spectral-Resource.md LT1/LT2,
// ../All-Power-Active-Gram-Nil-Cancellation.md H1/H3,
// independently audited norm lower j0 >= (dd(1-16g)+cs*v)/gam
// and j0 >= v+(1-16g)/32 (dropping nonnegative eta_N safely).

function ltGlobalRows(b1,b2,e,t){
 const A=sub(rat(1),e),eps=add(add(A,b1),sc(t,2));
 const ell=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])];
 const cs=rat(20761,10000),gam=rat(642,275),dd=sub(rat(963,400),cs);
 const rows=[];
 // Each initial row is k*j0 + v + G*g <= rhs.
 const initial=[
  [rat(1),rat(9),eps],
  [sub(rat(1),rat(2,Q1)),rat(8),sub(eps,rat(1,16))],
  [sub(rat(1),rat(2,Q2)),rat(8),sub(sub(eps,rat(1,16)),sc(ell,2,Q2))]
 ];
 for(const [k,G,rhs] of initial){
  if(k[0]<0n)throw Error("LT rank coefficient");
  // lower j0 >= v + (1-16g)/32
  let ag=sub(G,sc(k,1,2)),av=add(rat(1),k),rr=sub(rhs,sc(k,1,32));
  rows.push([ag[0],av[0],rr[1]]);
  // stronger lower j0 >= [dd*(1-16g)+cs*v]/gam
  ag=sub(G,sc(div(mul(k,dd),gam),16));
  av=add(rat(1),div(mul(k,cs),gam));
  rr=sub(rhs,div(mul(k,dd),gam));
  rows.push([ag[0],av[0],rr[1]]);
 }
 return rows;
}

// Return a certified upper on 1.54*Delta_N from the j=2 all-power
// H1/H3 intersection; eta0 dropped safely. ucap is actual upper on u2.
function allpowerH3j2Upper(b1,b2,e,rawU2,ucap){
 if(ucap<=0n||ucap>S)return null;
 const A0=sub(rat(1),e),u=point(ucap);
 const ell=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])];
 const bottomLower=mul(A0,sub(rat(1),u));
 const base=add(sub(rat(1),b1),mul(rat(254,100),sub(ell,bottomLower)));
 const Huni2=sc(mul(b2,log(div(A0,b2))),1,2);
 const logu=log(u),delta=point(max(0n,rawU2-REQ2));
 // H3_j2: Htop2-Huni2 <= b2*ln(ucap)/2
 const R3=add(base,mul(rat(1835,1000),add(sub(delta,Huni2),sc(mul(b2,logu),1,2))));
 // H1_j2 + L2 <= delta + 2*(Htop2-Huni2)
 const R1=add(base,mul(rat(367,100),add(delta,mul(b2,logu))));
 return min(R1[1],R3[1]);
}

// Integration against existing strong12:
// 1) Insert functions before lpCheck.
// 2) Change lpCheck(lines,b1,b2,e,t,rawU1) to
//    lpCheck(lines,b1,b2,e,t,rawU1,rawU2,ucap).
// 3) In lpCheck change const Bcancel2=... to let Bcancel2=...
//    immediately after that line, add:
//      const BJ2=allpowerH3j2Upper(b1,b2,e,rawU2,ucap);
//      if(BJ2!==null) Bcancel2=point(min(Bcancel2[1],BJ2));
//      global.push(...ltGlobalRows(b1,b2,e,t));
//    Existing uses of Bcancel2 are exclusively RHS with positive coefficient
//    (subtract known constants only), so taking point of an upper is safe.
// 4) Pass rawU2,ucap to both lpCheck calls from test() after ucap computed.
// 5) Optional simple lower-trace-only patch: omit allpowerH3j2Upper and
//    new function arguments; insert only global.push(...ltGlobalRows(...)).
// All rows [gCoeff,vCoeff,RHS] use nonnegative g,v, downward coeffs and
// upward RHS. No new scalar variable, no double counting determinant loss.
