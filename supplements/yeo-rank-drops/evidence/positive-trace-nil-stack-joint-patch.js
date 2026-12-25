// Exact outward affine positive-trace nil-sector joint stack-power rows.
// Requires strong12 interval helper constants and directLower/propagateLower.
// The original fU/entropy rows remain unchanged; this is a separate necessary inequality.
// No reuse of the full old entropy: theta<1 uses only fraction (1-theta) of D_x for j=1.
function posNilStackRows(b1,b2,e,t,ucap){
 const A0=sub(rat(1),e),ell=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])],rows=[];
 const cs=rat(20761,10000),gam=rat(642,275),dd=sub(rat(963,400),cs);
 for(let [j,b,ej,req] of [[1,b1,rat(0),REQ1],[2,b2,ell,REQ2]]){
  // Top-r cap on both X factors is valid by singular-value minmax.
  const A=j===1?A0:mul(A0,point(ucap));
  if(A[0]<=0n||b[0]<=0n)continue;
  const D=add(add(sc(b,16),sc(t,8)),A);
  if(D[0]<=0n)continue;
  const a=sqrt(div(A,b)),l=sqrt(div(D,b));
  if(l[0]<=0n)continue;
  // Any fixed L>0, selected by a boxwise anchor upper; no optimization claim.
  const L0=div(add(sqrt(mul(A,D)),e),b);
  const Ly=sc(add(L0,sqrt(add(mul(L0,L0),div(mul(sc(EULER,64),e),b)))),1,2);
  if(Ly[1]<=0n)continue;
  const L=point(Ly[1]),K=div(mul(a,l),L);
  const raw=add(add(add(mul(b,sub(log(L),rat(1))),div(add(sqrt(mul(A,D)),e),L)),div(mul(sc(EULER,8),e),mul(L,L))),sc(mul(b,log(div(A,b))),j,2));
  // L_j bound not added if another entropy/transfer resource uses the same denominator;
  // here this row is entirely independent and subtracts it once.
  let Lmin=0n;
  if(j===1){
    Lmin=max(directLower(b,e),propagateLower(b,e,ell[1]));
  }else{
    const total=add(A,e);
    Lmin=max(directLower(b,e,total),propagateLower(b,e,ell[1],A,total));
  }
  const rhs0=sub(sub(raw,point(req)),point(Lmin));
  for(let [pi,qi] of [[40,43],[41,43],[41,44],[41,45],[42,45],[42,46],[43,47],[44,48]]){
   let p=rat(pi,10),q=rat(qi,10),u=sub(div(rat(1),p),div(rat(1),q));
   const h0=sub(b,div(add(mul(q,b),div(D,q)),sc(l,2)));
   const hz=div(mul(sub(q,p),sub(rat(1),div(rat(16),mul(p,q)))),sc(l,2));
   const hv=neg(div(u,sc(l,2)));
   if(hz[0]<=0n)continue;
   for(let th of (j===1?[rat(1),rat(1,2)]:[rat(2)])){
    const k=div(mul(th,K),add(th,K));
    let aj=mul(k,hz),av=mul(k,hv),rhs=add(sub(rhs0,mul(k,h0)),mul(aj,ej));
    const make=(aj,av,rhs)=>{
     if(aj[0]<=0n)return;
     // stronger normalized orbit jlower
     const q=div(aj,gam);
     const g=sc(mul(q,dd),-16),v=add(av,mul(q,cs)),r=sub(rhs,mul(q,dd));
     rows.push([g[0],v[0],r[1]]);
     // old linear nil deficit j0 >= v+(1-16g)/32
     const gg=sc(aj,-1,2),vv=add(av,aj),rr=sub(rhs,sc(aj,1,32));
     rows.push([gg[0],vv[0],rr[1]]);
    };
    if(th[0]===BigInt(j)*S){make(aj,av,rhs);continue;}
    // This branch only j=1; bottom j0 among all nonzero X singulars has energy≤v.
    let rem=sc(sub(rat(1),th),1,2);
    for(let [a0,b0] of [[80,112],[80,125],[90,120],[100,125],[100,150],[110,150]]){
     let alpha=rat(a0,100),kap=rat(b0,100),coeff=log(div(kap,alpha));
     let c0=add(sub(mul(b,log(div(A,b))),mul(alpha,A)),mul(b,add(rat(1),log(alpha))));
     make(add(aj,mul(rem,coeff)),sub(av,mul(rem,sub(kap,alpha))),sub(rhs,mul(rem,c0)));
    }
   }
  }
 }
 return rows;
}
// Integrate into lpCheck as an optional independent FM row family:
//   global.push(...posNilStackRows(b1,b2,e,t,ucap));
// and pass the existing ucap argument; if unavailable, S is always safe.
// The current code uses fixed-point intervals, req lower, and coefficient lower on g,v≥0.
// For a cost-sensitive implementation first use theta=j and 2 anchors only; no full run done.
