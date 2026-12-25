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
function fUTan(j,b,e,t){
 const b0=point(fl(b[0]+b[1],2n)),e0=point(fl(e[0]+e[1],2n)),tt=point(t[1]),A0=sub(rat(1),e0),A=sub(rat(1),e),K0=add(sc(tt,8),A0),K=add(sc(tt,8),A);
 const bb=mul(b0,b0),J0=add(sc(bb,16),mul(K0,b0)),J=add(sc(bb,16),mul(K,b0));
 const rad0=mul(A0,J0),rad=mul(A,J);
 if(rad0[0]<=0n||rad[0]<=0n||add(sc(point(b[0]),16),K)[0]<=0n)return fU(j,b,e,t);
 const P0=sqrt(rad0),P=sqrt(rad),q=sqrt(b0);
 const G0=add(P0,mul(e0,q)),S0=div(G0,b0);
 const L=point(sc(add(point(S0[1]),sqrt(add(mul(point(S0[1]),point(S0[1])),mul(sc(EULER,64),e0)))),1,2)[1]);
 if(L[0]<=0n)return fU(j,b,e,t);
 const L2=mul(L,L),Alog=sc(log(A0),j,2),clog=sc(log(b0),j+1,2);
 const br=add(add(sub(log(L),rat(1)),div(mul(sc(EULER,8),e0),L2)),Alog);
 let F0=add(mul(b0,sub(br,clog)),div(G0,L));
 let dGe=sub(q,div(add(J0,mul(A0,b0)),sc(P0,2)));
 let dFe=add(mul(b0,sub(div(sc(EULER,8),L2),div(rat(j,2),A0))),div(dGe,L));
 let dGb=add(div(mul(A,add(sc(b0,32),K)),sc(P,2)),div(e,sc(q,2)));
 let dFb=add(sub(add(add(sub(log(L),rat(1)),div(mul(sc(EULER,8),e),L2)),sc(log(A),j,2)),sc(add(log(b0),rat(1)),j+1,2)),div(dGb,L));
 let ub=add(add(F0,mul(dFe,sub(e,e0))),mul(dFb,sub(b,b0)))[1];
 return min(fU(j,b,e,t),ub);
}


function fUTanAff(j,b,e,t,bs,es,cs){
 const old=add(point(fU(j,b,e,t)),add(add(mul(b,bs),mul(e,es)),cs))[1];
 const b0=point(fl(b[0]+b[1],2n)),e0=point(fl(e[0]+e[1],2n)),tt=point(t[1]),A0=sub(rat(1),e0),A=sub(rat(1),e),K0=add(sc(tt,8),A0),K=add(sc(tt,8),A);
 const bb=mul(b0,b0),J0=add(sc(bb,16),mul(K0,b0)),J=add(sc(bb,16),mul(K,b0));
 const rad0=mul(A0,J0),rad=mul(A,J);
 if(rad0[0]<=0n||rad[0]<=0n||add(sc(point(b[0]),16),K)[0]<=0n)return old;
 const P0=sqrt(rad0),P=sqrt(rad),q=sqrt(b0);
 const G0=add(P0,mul(e0,q)),S0=div(G0,b0);
 const L=point(sc(add(point(S0[1]),sqrt(add(mul(point(S0[1]),point(S0[1])),mul(sc(EULER,64),e0)))),1,2)[1]);
 if(L[0]<=0n)return old;
 const L2=mul(L,L),Alog=sc(log(A0),j,2),clog=sc(log(b0),j+1,2);
 const br=add(add(sub(log(L),rat(1)),div(mul(sc(EULER,8),e0),L2)),Alog);
 let F0=add(add(mul(b0,sub(br,clog)),div(G0,L)),add(add(mul(b0,bs),mul(e0,es)),cs));
 let dGe=sub(q,div(add(J0,mul(A0,b0)),sc(P0,2)));
 let dFe=add(mul(b0,sub(div(sc(EULER,8),L2),div(rat(j,2),A0))),div(dGe,L));
 let dGb=add(div(mul(A,add(sc(b0,32),K)),sc(P,2)),div(e,sc(q,2)));
 let dFb=add(sub(add(add(sub(log(L),rat(1)),div(mul(sc(EULER,8),e),L2)),sc(log(A),j,2)),sc(add(log(b0),rat(1)),j+1,2)),div(dGb,L));
 dFe=add(dFe,es); dFb=add(dFb,bs);
 let ub=add(add(F0,mul(dFe,sub(e,e0))),mul(dFb,sub(b,b0)))[1];
 return min(old,ub);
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

const Q=Q1,TN=rat(Q1,32),CN=rat(8894,10000),RR=rat(133,200),CHI=add(rat(1),sc(LN2,8,Q)),A00=sub(rat(15),sc(LN2,4)),H4=sub(add(rat(20),sc(RR,15)),sc(LN2,2)),K4=add(RR,sc(LN2,4,Q)),E4=add(rat(1),RR);
function globalRows(b1,b2,e,rawU1){
 const A=sub(rat(1),e),rows=[];
  // Actual nil outgoing energy cancels between norm-aware necessary deficit and active Gram lower.
  const cD=rat(155,100),CD=rat(404,100),MD=sc(CD,1,2),K=div(rat(850),cD);
  const B0=add(sub(rat(1),b1),mul(CD,point(max(0n,rawU1-REQ1))));
  for(let {mu,a,D,logD} of tang){
   const cn=add(sub(logD,rat(1)),div(rat(1),D)), sl=div(a,mul(D,A));
   const my=mul(MD,mu), nv0=mul(mul(MD,b1),sl), bb0=add(B0,mul(mul(MD,b1),cn));
   let ag=sub(neg(sc(cD,1,2)),sc(my,1712,928)),av=sub(sc(my,850,928),nv0),rr=sub(sub(bb0,sc(my,107,928)),sc(cD,1,32));
   rows.push([ag[0],av[0],rr[1]]);
   const B=sub(rat(78),mul(K,my));
   if(B[1]<=0n){
    ag=add(rat(-1712),sc(B,1712,928));av=sub(sc(B,-850,928),mul(K,nv0));rr=sub(add(sc(B,107,928),mul(K,bb0)),rat(107));
    rows.push([ag[0],av[0],rr[1]]);
   }
  }
 // Weighted reverse-lattice/nil volume inequality using t in [0,1].
 const ell=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])];
 const L2=point(max(directLower(b2,e),propagateLower(b2,e,ell[1])));
 const Huni=sc(mul(b1,log(div(A,b1))),1,2),delta=point(max(0n,rawU1-REQ1));
 const lnC=rat(404,100),cn=rat(155,100);
 for(const ti of [1,2,3,4]){
  const t=rat(ti,4),oneT=add(rat(1),t),rem=sub(rat(1),t),M=div(sc(mul(rem,cn),2),sc(lnC,850));
  for(const [ai,bi] of [[80,112],[80,125],[90,120],[100,125],[100,150],[110,150]]){
   const alpha=rat(ai,100),k=rat(bi,100),P=sub(mul(oneT,log(div(k,alpha))),sc(M,78));
   if(P[0]<=0n)continue;
   const slope=mul(oneT,sub(k,alpha)),G=sc(M,1712);
   let cons=mul(oneT,sub(mul(alpha,A),mul(b1,add(rat(1),log(alpha)))));
   cons=add(cons,mul(ell,sub(mul(t,add(rat(1),log(k))),log(oneT))));
   cons=add(sub(cons,sc(Huni,2)),sc(delta,2));
   cons=add(cons,div(sc(mul(rem,sub(rat(1),b1)),2),lnC));
   cons=sub(sub(cons,sc(mul(t,L2),2)),sc(M,107));
   const ag=sub(sc(P,-1712,928),G),av=sub(sc(P,850,928),slope),rr=sub(cons,sc(P,107,928));
   rows.push([ag[0],av[0],rr[1]]);
  }
 }
 // Independent stronger normalized orbit constants (q33).
 const cs=rat(20761,10000),gam=rat(642,275),dd=sub(rat(963,400),cs),ad=sub(gam,cs);
 for(const ti of [1,2,3,4]){
  const t=rat(ti,4),oneT=add(rat(1),t),rem=sub(rat(1),t),M=div(sc(mul(rem,cn),2),mul(lnC,cs));
  for(const [ai,bi] of [[80,112],[80,125],[90,120],[100,125],[100,150],[110,150]]){
   const alpha=rat(ai,100),k=rat(bi,100),P=sub(mul(oneT,log(div(k,alpha))),mul(M,ad));
   if(P[0]<=0n)continue;
   const slope=mul(oneT,sub(k,alpha)),G=sc(mul(M,dd),16);
   let cons=mul(oneT,sub(mul(alpha,A),mul(b1,add(rat(1),log(alpha)))));
   cons=add(cons,mul(ell,sub(mul(t,add(rat(1),log(k))),log(oneT))));
   cons=add(sub(cons,sc(Huni,2)),sc(delta,2));
   cons=add(cons,div(sc(mul(rem,sub(rat(1),b1)),2),lnC));
   cons=sub(sub(cons,sc(mul(t,L2),2)),mul(M,dd));
   const Pnorm=div(P,gam);
   const ag=sub(sc(mul(Pnorm,dd),-16),G),av=sub(mul(Pnorm,cs),slope),rr=sub(cons,mul(Pnorm,dd));
   rows.push([ag[0],av[0],rr[1]]);
  }
 }
 return rows;
}
function globallyImpossible(rows,A){
 let L=[[-S,0n,0n],[16n*S,S,A[1]],...rows];
 let P=[],M=[],L0=[];
 for(let row of L){if(row[0]>0n)P.push(row);else if(row[0]<0n)M.push(row);else L0.push([row[1],row[2]])}
 let ln=0n,ld=S,hn=A[1],hd=S,possible=true;
 function bound(b,c){if(b===0n){if(c<0n)possible=false}else if(b>0n){if(c*hd<hn*b){hn=c;hd=b}}else {let n=-c,d=-b;if(n*ld>ln*d){ln=n;ld=d}}if(ln*hd>hn*ld)possible=false}
 for(let [b,c] of L0){bound(b,c);if(!possible)return true}
 for(let [a,b,c] of P)for(let [g,v,r] of M){bound((-g)*b+a*v,(-g)*c+a*r);if(!possible)return true}
 return false;
}
// Active rational Gram log-deficit + nonzero spectral product.
const LD_CS=rat(88,100),LD_P=rat(3,4); // c_s=.88, a_s-c_s+b_s=.75
function ldConst(){return sc(mul(LD_CS,LN2),1,4);} // 2 c_s ln2/8
function ldK(qj){return sc(mul(LD_CS,LN2),8,qj);}
function ldTheta(A0,e,u){return add(u,mul(sub(rat(1),u),e));} // u*A0+eta
function ldLower(b1,b2,e,t,rawU1,rawU2,ucap){
 if(ucap<=0n||ucap>S)throw Error("ld ucap");
 const A0=sub(rat(1),e),ell=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])];
 let lo=0n;
 for(let [j,bj,raw,req,qj,u] of [[1,b1,rawU1,REQ1,Q1,rat(1)],[2,b2,rawU2,REQ2,Q2,point(ucap)]]){
   const Huni=sc(mul(bj,log(div(A0,bj))),1,2),delta=point(max(0n,raw-req));
   const Hdiff=sc(mul(bj,log(u)),j-1,2);
   const Qconst=add(sub(bj,ldTheta(A0,e,u)),ldConst());
   const zL=div(sub(Qconst,mul(LD_P,add(sub(delta,Huni),Hdiff))),ldK(qj));
   lo=max(lo,add(zL,j===1?rat(0):ell)[0]);
   // Correlated raw stack plus (j-1) top log and affine objective.
   const bs=add(rat(-4,3),sc(log(u),j-1,2)),es=sc(sub(rat(1),u),4,3),cs=sc(u,4,3);
   const W=point(fUTanAff(j-1,bj,e,t,bs,es,cs));
   const zAffine=div(add(ldConst(),mul(LD_P,sub(point(req),W))),ldK(qj));
   lo=max(lo,add(zAffine,j===1?rat(0):ell)[0]);
// Independent endpoint B using L_j<=deltaRaw+j*(Htop-Huni).
   const Lcap=add(delta,sc(mul(bj,log(u)),j,2));
   const zB=div(sub(Qconst,sc(mul(LD_P,Lcap),2)),ldK(qj));
   lo=max(lo,add(zB,j===1?rat(0):ell)[0]);
   const bsB=add(rat(-2,3),sc(log(u),j,2)),esB=sc(sub(rat(1),u),2,3),csB=sc(u,2,3);
   const WB=point(fUTanAff(j,bj,e,t,bsB,esB,csB));
   const zBAff=div(add(ldConst(),sc(mul(LD_P,sub(point(req),WB)),2)),ldK(qj));
   lo=max(lo,add(zBAff,j===1?rat(0):ell)[0]);

 }
 return lo;
}
function ldEntropyExtra(lines,b1,b2,e,rawU1,rawU2,ucap){
 const A0=sub(rat(1),e),ell=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])];
 if(ucap<=0n||ucap>S)return;
 for(let [j,bj,raw,req,qj,u] of [[1,b1,rawU1,REQ1,Q1,rat(1)],[2,b2,rawU2,REQ2,Q2,point(ucap)]]){
   const cap=mul(A0,u),kq=div(ldK(qj),LD_P);
   const Qconst=add(sub(bj,ldTheta(A0,e,u)),ldConst());
   const E=add(sc(point(max(0n,raw-req)),2),sc(mul(bj,log(u)),j)); // 2 deltaRaw+j*b_j ln u
   for(let {mu,a,D,logD} of tang){
      const den=sub(mu,kq);if(den[0]<=0n)continue;
      const slope=div(mul(bj,a),mul(mul(cap,D),den));
      const lnConst=add(sub(logD,rat(1)),div(rat(1),D));
      const off=div(add(sub(E,div(Qconst,LD_P)),mul(bj,lnConst)),den);
      lines.push(makeLine(slope,add(off,j===1?rat(0):ell)));
   }
 }
}

// Independent V>=g*ln4 in the same determinant cancellation, gives g upper.
function ldGlobalG(b1,b2,e,t,rawU1,rawU2,ucap){
 const rows=[],coef=sc(mul(LD_CS,LN2),4);
 if(ucap<=0n||ucap>S)return rows;
 for(let [j,bj,raw,req,u] of [[1,b1,rawU1,REQ1,rat(1)],[2,b2,rawU2,REQ2,point(ucap)]]){
   const W=point(fUTanAff(j-1,bj,e,t,add(rat(-4,3),sc(log(u),j-1,2)),sc(sub(rat(1),u),4,3),sc(u,4,3)));
   const WB=point(fUTanAff(j,bj,e,t,add(rat(-2,3),sc(log(u),j,2)),sc(sub(rat(1),u),2,3),sc(u,2,3)));
   const rhs=min(mul(LD_P,sub(W,point(req)))[1],sc(mul(LD_P,sub(WB,point(req))),2)[1]);
   rows.push([coef[0],0n,rhs]);
 }
 return rows;
}

function lpCheck(lines, b1,b2,e,t,rawU1,rawU2,ucap){
 const jl=ldLower(b1,b2,e,t,rawU1,rawU2,ucap); const Ahi=sub(rat(1),e)[1];
 if(jl>b1[1])return true; for(let [aa,bb] of lines){if(bb+(aa>0n?ce(aa*Ahi,S):0n)<jl)return true;}
 let A=sub(rat(1),e),B=sub(A,t); const global=globalRows(b1,b2,e,rawU1); const Huni=sc(mul(b1,log(div(A,b1))),1,2),Bcancel=add(sub(rat(1),b1),sc(sub(point(max(0n,rawU1-REQ1)),Huni),202,100));
 const Bcancel2=add(sub(rat(1),b1),sc(sub(point(max(0n,rawU1-REQ1)),Huni),1835,1000));
 global.push([rat(-155,200)[0],0n,sub(Bcancel,rat(155,3200))[1]]);
 global.push([rat(-154,200)[0],0n,sub(Bcancel2,rat(154,3200))[1]]);
 global.push(...ldGlobalG(b1,b2,e,t,rawU1,rawU2,ucap));
 if(globallyImpossible(global,A))return true;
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

  const ell=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])],CHI2=add(rat(1),sc(LN2,8,Q2)),K42=add(RR,sc(LN2,4,Q2)),TN2=rat(Q2,32),CN2=rat(8813,10000);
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
  let L=[[-S,0n,0n],[A00[0],nv,nr],[A00[0],nv2,nr2],[-1712n*S,850n*S-928n*aa,928n*bb-107n*S],[0n,-aa,bb-jl]];
  L.push(...global,[-1712n*S,-78n*aa,add(point(78n*bb-107n*S),mul(div(rat(850),rat(155,100)),Bcancel))[1]]);
  const cs=rat(20761,10000),gam=rat(642,275),dd=sub(rat(963,400),cs),ad=sub(gam,cs);
  L.push([sc(dd,-16)[0],sub(cs,mul(gam,point(aa)))[0],sub(mul(gam,point(bb)),dd)[1]]);
  L.push([sc(dd,-16)[0],neg(mul(ad,point(aa)))[0],add(sub(mul(ad,point(bb)),dd),mul(div(cs,rat(155,100)),Bcancel))[1]]);
 L.push([sc(dd,-16)[0],neg(mul(ad,point(aa)))[0],add(sub(mul(ad,point(bb)),dd),mul(div(cs,rat(154,100)),Bcancel2))[1]]);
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
  if(feasible){if(VERIFY_SAMPLE){
const input={"v":["14305221864277247418337","20067411780086000000000"],"g":["2022248411082472779","191268199247528000000000"],"x":["499204787533830981050093714318206715609104311677","2133591507178695891099083947922000000000000000000"],"j":["1032444958323746191730670853283","1254213236255375000000000000000"]};let D=Object.values(input).reduce((u,p)=>u*BigInt(p[1]),1n);let num=Object.fromEntries(Object.entries(input).map(([n,p])=>[n,BigInt(p[0])*(D/BigInt(p[1]))]));
const {v:vv,g:gg,x:xx,j:jj}=num;
const valid=vv* S>=lo*D&&vv*S<=hi*D&&jj*S>=jl*D&&aa*vv+bb*D===S*jj&&lines.every(([a,b])=>S*jj<=a*vv+b*D)&&L.every(([a,b,c])=>a*gg+b*vv<=c*D)&&upper.every(([a,b,c,r])=>a*gg+b*xx+c*vv<=r*D)&&lower.every(([a,b,c,r])=>a*gg+b*xx+c*vv>=r*D);
if(valid)VERIFIED_SAMPLE=true;
}return false;}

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
function crossCap(b1,b2,e,rawU1){
 if(e[1]===0n)return 0n;
 const L=point(max(0n,rawU1-REQ1)),eta=point(e[1]);
 let pc=null;
 for(let i=0;i<=11;i++){
  let c=add(rat(1),sc(LN2,i));
  let u=div(add(sc(L,2),sc(eta,2**i)),c)[1];pc=pc===null?u:min(pc,u);
 }
 const B=add(add(sc(L,2),mul(sc(LN2,4),point(pc))),sc(eta,1,16));
 let kc=null;
 for(let i=1;i<=12;i++){
  let c=add(rat(1),sc(LN2,i-2));
  if(c[0]<=0n)continue;
  let u=div(add(B,sc(eta,2**i)),c)[1];kc=kc===null?u:min(kc,u);
 }
 // Complementary active projection and reverse rational Gram:
 // kE+b2 <= 1-eta0+(3/ln2)L1-2a0 L2, k <= kE+p0.
 const L2=point(max(directLower(b2,e),propagateLower(b2,e,max(0n,b1[1]-b2[0]))));
 const a2=add(div(rat(1),sc(LN2,2)),rat(1,2));
 const kec=sub(add(sub(rat(1),b2),div(sc(L,3),LN2)),mul(a2,L2))[1];
 kc=min(kc,max(0n,kec)+pc);
 return max(0n,kc);
}
function entropyLines(b1,b2,e,U1,U2,umin,ucap,rawU1,rawU2){
 let A=sub(rat(1),e),k=div(b1,A),l=[max(0n,b1[0]-b2[1]),max(0n,b1[1]-b2[0])],delta=point(max(0n,U1-REQ1)),U0=sqrt(mul(b1,delta));
 let lines=[makeLine(k,U0),[0n,b1[1]]];
 const tm=point(crossCap(b1,b2,e,rawU1));
 const Luni=sc(mul(b1,log(div(A,b1))),1,2);
 const lam=max(sub(Luni,delta)[0],neg(add(mul(sc(LN2,2),tm),sc(e,1,32)))[0]);
 const gram=add(e,div(add(sub(rat(1),b1),mul(sc(LN2,808,100),tm)),rat(155,100)));
 const epsCoeff=rat(72*16*15+144*225,100*225*15);
 const signed=div(sub(add(add(sub(A,b1),mul(sc(log(rat(15)),72,100),tm)),mul(e,epsCoeff)),sc(point(lam),26,10)),rat(155,100));
 lines.push([S,gram[1]],[S,signed[1]]);
 const cD=rat(155,100),denD=rat(404,100);
 const rawDelta=point(max(0n,rawU1-REQ1));
 const Edef=add(sub(rat(1),b1),mul(cD,e));
 const Lupper=rawDelta;
 const plain=div(add(Edef,mul(denD,Lupper)),cD);
 lines.push([S,plain[1]]);
 const alt=div(add(sub(Edef,sc(Luni,26,10)),sc(rawDelta,26,10)),cD);
 lines.push([S,alt[1]]);
 // Joint affine control: first actual nil log entropy plus L1>=cD*(j0-v)/denD-Edef/denD.
 const c2=div(sc(cD,2),denD);
 for(let {mu,a,D,logD} of tang){
   const slope=div(add(div(mul(b1,a),mul(A,D)),c2),add(mu,c2));
   const c0=add(sub(logD,rat(1)),div(rat(1),D));
   const off=div(add(add(sc(rawDelta,2),div(sc(Edef,2),denD)),mul(b1,c0)),add(mu,c2));
   lines.push(makeLine(slope,off));
 }
 let uc=point(ucap),D2=add(point(U2-REQ2),mul(b2,log(uc)))[1];
 // Linked reverse lattice and weighted first+top2 X-volume entropy.
 const A2new=mul(A,uc),C2new=add(uc,mul(sub(rat(1),uc),e)),ellHi=max(0n,b1[1]-b2[0]);
 const L2new=point(max(directLower(b2,e,C2new),propagateLower(b2,e,ellHi,A2new,C2new)));
 for(let ai of [7,8,9,10,11,12,14])for(let bi of [11,12,13,14,16,18,20]){
  if(bi<=ai)continue;
  const al=rat(ai,10),be=rat(bi,10),th=sub(be,al),denW=sc(log(div(be,al)),2);
  const ellcoef=sub(add(rat(1),log(be)),LN2);
  const rhsW=sub(add(sub(sub(add(mul(sc(al,2),A),sc(rawDelta,2)),mul(sc(b1,2),add(rat(1),log(al)))),sc(Luni,2)),mul(l,ellcoef)),sc(L2new,2));
  lines.push(makeLine(div(sc(th,2),denW),div(rhsW,denW)));
 }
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
 ldEntropyExtra(lines,b1,b2,e,rawU1,rawU2,ucap);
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
// Optional next=b2 only for the j=1 starting rank. Correlated lower
// b_{1+k} >= b2-(k-1)(b1-b2) for k>=1, so avoid paying b1 width twice.
function futureRankLower(b,ellHi,k,next=null){
 if(k<=0n)return b[0];
 return next===null?b[0]-k*ellHi:max(b[0]-k*ellHi,next[0]-(k-1n)*ellHi);
}
function weightedReverse(b,ellHi,A2,terminal,next=null){
 const delta=b[0]-A2[1];if(delta<=0n)return 0n;
 let acc=rat(0),p=rat(1),best=0n;
 const n1=ellHi>0n?fl(delta,ellHi):24n;
 const n2=next!==null&&ellHi>0n?max(0n,fl(next[0]-A2[1],ellHi)+1n):n1;
 const maxN=ellHi>0n?min(24n,max(n1,n2)+2n):24n;
 for(let k=1n;k<=maxN;k++){
  const br=futureRankLower(b,ellHi,k,next);
  acc=add(acc,mul(p,mul(LN2,point(br-A2[1]))));
  p=mul(p,RHO);
  const end=br-terminal[1];
  const term=end>0n?mul(p,mul(LN2,point(end))):rat(0);
  best=max(best,add(acc,term)[0]);
 }
 return best;
}
function propagateLower(b,e,ellHi,A2=sub(rat(1),e),terminal=rat(1),next=null){
 // At least one reverse step; adaptive top-r2 energy cap valid only thereafter.
 const delta=b[0]-A2[1];
 if(delta<=0n)return 0n;
 if(ellHi===0n)return 1000n*S;
 const n=fl(delta,ellHi),n2=next!==null?max(0n,fl(next[0]-A2[1],ellHi)+1n):n;
 let best=0n;
 for(let k of [max(0n,n-2n),max(0n,n-1n),n,n+1n,max(0n,n2-1n),n2,n2+1n]){
  if(k===0n)continue;
  const end=futureRankLower(b,ellHi,k,next);
  let term=0n;
  if(end>terminal[1]) term=mul(LN2,point(end-terminal[1]))[0];
  // future ranks lower bound is an affine arithmetic progression from k=1.
  const first=futureRankLower(b,ellHi,1n,next)-A2[1];
  const ans=fl(2n*k*first-k*(k-1n)*ellHi,4n)+term;
  best=max(best,ans);
 }
 return max(best,weightedReverse(b,ellHi,A2,terminal,next));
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
 let U1=fUTan(1,b1,e,t),U2=fUTan(2,b2,e,t); const rawU1=U1,rawU2=U2;
 const ellHi=max(0n,b1[1]-b2[0]),D2=max(directLower(b2,e),propagateLower(b2,e,ellHi)),H2=sc(mul(b2,log(div(sub(rat(1),e),b2))),1,2)[1];
 const D1=max(max(directLower(b1,e),propagateLower(b1,e,ellHi,undefined,undefined,b2)),D2-H2);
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
  const d1=max(max(D1,splitDL1(b1,b2,e,min(U2,rawU2-d2))),max(d2-h2,propagateLower(b1,e,ellHi,A2,total,b2)));
  const a=rawU1-d1,c=rawU2-d2;
  if(a>=U1&&c>=U2)break;
  U1=min(U1,a);U2=min(U2,c);
 }
 if(U1<REQ1)return 1;
 if(U2<REQ2)return 2;
 let umin=expP(fl((REQ2-U2)*S,b2[0]))[0],pmax=min(S,ce(b2[1]*S,b1[0]));
 umin=min(umin,S-1n); // conservative
 if(umin>pmax&&pmax>0n){
  let p=point(pmax),u=point(umin),onep=sub(rat(1),p),oneu=sub(rat(1),u);
  let kl=add(mul(p,log(div(p,u))),mul(onep,log(div(onep,oneu))))[0];kl=max(0n,kl);
  let loss=fl(b1[0]*kl,2n*S);if(U1-loss<REQ1)return 3;
 }


 const T=rat(Q1,32),C=rat(8894,10000),E0=sub(rat(1),e);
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
 let L=entropyLines(b1,b2,e,U1,U2,umin,ucap,rawU1,rawU2);
 if(L.impossible)return 7;
 if(lpCheck(L.preliminary,b1,b2,e,t,rawU1,rawU2,ucap))return 8;
 if(lpCheck(L.more(),b1,b2,e,t,rawU1,rawU2,ucap))return 9;
 return -1;
}
function clamp(box){let [b1,b2,e,t]=box;b1[0]=max(b1[0],b2[0]);b2[1]=min(b2[1],b1[1]);if(b1[0]>b1[1]||b2[0]>b2[1])return false;
 let maxT=sqrt(mul(sub(rat(1),point(e[0])),point(b2[1])))[1];t[0]=max(t[0],-maxT);t[1]=min(t[1],maxT);return box.every(x=>x[0]<=x[1]);
}

function solve(limit=10000,init=null){
 let q=init?init.pending.map(b=>b.map(x=>x.map(BigInt))):[[[rat(95,100)[0],rat(108,100)[1]],[rat(9,10)[0],rat(104,100)[1]],[rat(15,1000)[0],rat(1,10)[1]],[0n,rat(1,5)[1]]]],
 count=init?init.count:0,hist=init?init.hist.slice():Array(10).fill(0),w=[1n,1n,2n,1n],steps=init?init.steps:0;
 while(q.length&&count<limit){let box=q.pop();count++;if(count%25000===0)console.error(JSON.stringify({count:count-1,hist,steps,pending:[...q,box].map(b=>b.map(x=>x.map(String)))}));if(!clamp(box)){hist[0]++;continue}let t=test(box);if(t>=0){hist[t]++;continue}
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
for (const [qj,cn] of [[Q1,rat(8894,10000)],[Q2,rat(8813,10000)]]){
 const gam=add(rat(2),rat(8*69,50*qj));
 check(mul(mul(cn,gam),rat(6931,10000))[0]>rat(1439,1000)[1],"tight q33 spectral C");
 const ex=sub(sc(cn,2),div(rat(376,100),sc(gam,2)));
 check(ex[0]>rat(9,10)[1]&&ex[0]>div(mul(cn,rat(12,1000)),rat(133,200))[1],"tight q33 exceptional margin");
}
check(LN2[0]>rat(6931,10000)[1],"ln2 lower");
check(expP(S)[1]<rat(2719,1000)[0],"Euler upper");
check(mul(rat(20761,10000),LN2)[0]>rat(1439,1000)[1],"strong norm constant");
for (let [j,zlo,zhi,req] of [[1,rat(1,3),rat(10,7),REQ1],[2,rat(1,2),rat(20,9),REQ2]]) {
 const c=rat(j+1,2),alpha=sub(log(rat(5)),rat(1,10));
 function env(z){return add(rat(1,10),div(add(alpha,mul(c,log(z))),z));}
 function der(z){return sub(sub(c,alpha),mul(c,log(z)));}
 check(env(zlo)[1]<req && env(zhi)[1]<req && der(zlo)[0]>0n && der(zhi)[1]<0n,"rank domain "+j);
}
const etaBound=add(rat(1,10),sc(expP(sub(sc(sub(log(rat(37,10)),rat(1,10)),2,3),rat(1))[1]),3,2));
check(etaBound[1]<REQ2,"eta cutoff");
for(const [j,b,req] of [[1,rat(73,50),REQ1],[2,rat(13,10),REQ2]]){
 const c=rat(j+1,2),z=div(rat(1),b);
 const v=sub(sub(mul(b,log(add(rat(4),sqrt(z)))),mul(sc(b,j+1,2),log(b))),mul(LN2,sub(b,rat(1))));
 const derivative=sub(sub(log(rat(5)),mul(c,add(log(b),rat(1)))),LN2);
 check(v[1]<req && derivative[1]<0n,"direct rank cutoff");
}
check(rat(13,10)[1]<mul(rat(23,20),rat(23,20))[0],"trace cutoff");



let VERIFY_SAMPLE=false,VERIFIED_SAMPLE=false;
const centers=[1009891000,950253600,50142500,91589700].map(BigInt);
const center=centers.map(x=>[x,x]);check(clamp(center),"center");check(test(center)===8,"center pruned");
VERIFY_SAMPLE=true;const box=centers.map(x=>[x-500000n,x+500000n]);check(clamp(box),"box");const result=test(box);check(result===-1&&VERIFIED_SAMPLE,"exact box witness verified");console.log(JSON.stringify({result,verified:VERIFIED_SAMPLE,input:{"v":["14305221864277247418337","20067411780086000000000"],"g":["2022248411082472779","191268199247528000000000"],"x":["499204787533830981050093714318206715609104311677","2133591507178695891099083947922000000000000000000"],"j":["1032444958323746191730670853283","1254213236255375000000000000000"]}}));
