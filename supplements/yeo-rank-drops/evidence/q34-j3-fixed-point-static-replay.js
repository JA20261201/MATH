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



const names=["g","x","y","v0","v1","v2","j0","u2","u3","me","mo","te","to","alpha","V","L1","p0","B","pplus","E0","eta0","slack"],N=names.length;
const zI=rat(0),oneI=rat(1);
function C(x){return Array.from({length:N+1},(_,i)=>i===N?x:zI)}
function E(name){let z=C(zI);z[names.indexOf(name)]=oneI;return z}
function sum(...a){return a.reduce((x,y)=>x.map((v,i)=>add(v,y[i])),C(zI))}
function scale(x,c){return x.map(y=>mul(y,c))}
function minus(x,y){return sum(x,scale(y,rat(-1)))}
function midI(x){return Number(x[0]+x[1])/2e9}
function evFloat(x,z){return midI(x[N])+x.slice(0,N).reduce((a,v,i)=>a+midI(v)*z[i],0)}
function evExact(x,z){return x.slice(0,N).reduce((a,v,i)=>add(a,mul(v,z[i])),x[N])}
const vars=Object.fromEntries(names.map(n=>[n,E(n)]));
function variable(s){return vars[s]}
function buildOuter(o){
 const b=o.b.map(x=>rat(x,1000000000)),eta=rat(o.e,1000000000),tau=rat(o.t,1000000000),A0=sub(rat(1),eta),q=[34,32,30],rqs=q.map(qj=>sc(LN2,qj,16));
 const gamma=o.gamma==null?null:rat(o.gamma,1000000000),z=vars,one=C(rat(1));
 const v=[z.v0,z.v1,z.v2],u=[one,z.u2,z.u3],te=minus(z.te,one),to=minus(z.to,one);
 const ell=b.map(x=>sub(b[0],x)),zz=ell.map(x=>minus(z.j0,C(x)));
 const Aenergy=minus(minus(C(A0),scale(z.g,rat(16))),v[0]),Senergy=sum(z.x,z.y);
 const rows=[],logs=[],dom=[],cuts=[];
 function le(lhs,rhs,name,margin=false){let d=minus(lhs,rhs);if(margin)d=sum(d,z.slack);let a=d.slice(0,N).map(v=>v[0]),bb=-d[N][0];rows.push({a,b:bb,name});dom.push({lhs:d,name,margin});}
 function eq(lhs,rhs,name){le(lhs,rhs,name+"+");le(rhs,lhs,name+"-")}
 function logRule(lhs,base,terms,name){logs.push({lhs,base,terms,name});}
 function tangent(rule,anchors,tag,extra=null){let rhs=extra?sum(rule.base,extra):rule.base;for(let i=0;i<rule.terms.length;i++){let [w,arg]=rule.terms[i],t=anchors[i];rhs=sum(rhs,scale(sum(C(sub(log(t),rat(1))),scale(arg,div(rat(1),t))),w))}let d=minus(sum(rule.lhs,z.slack),rhs);rows.push({a:d.slice(0,N).map(v=>v[0]),b:-d[N][0],name:rule.name+tag});}
 function anchored(rule){let an=rule.terms.map(([w,arg])=>rat(5,4));tangent(rule,an,"@start")}
 // Coherent linear domain and common orbit variables
 le(sum(z.g,scale(z.slack,rat(0))),C(rat(1,16)),"g bound");
 le(Senergy,Aenergy,"energy",true);
 le(scale(z.slack,rat(0)),Aenergy,"energy nonnegative");
 le(z.j0,minus(C(b[0]),z.g),"j0 dimension");
 le(C(ell[2]),z.j0,"J3 nonneg");
 le(v[0],C(A0),"v0");
 le(v[1],v[0],"v1");le(v[2],v[1],"v2");
 le(z.u2,one,"u2");le(z.u3,z.u2,"u3");
 le(C(div(b[1],b[0])),z.u2,"u2 order");
 le(scale(z.u2,div(b[2],b[1])),z.u3,"u3 order");
 // Ordered group mean and bottom cumulative projected nil energy
 le(scale(minus(one,z.u2),sub(b[1],b[2])),scale(minus(z.u2,z.u3),sub(b[0],b[1])),"singular means1");
 le(scale(minus(z.u2,z.u3),b[2]),scale(z.u3,sub(b[1],b[2])),"singular means2");
 le(scale(minus(one,z.u2),A0),minus(v[0],v[1]),"bottom nil1");
 le(scale(minus(one,z.u3),A0),minus(v[0],v[2]),"bottom nil2");
 le(v[1],scale(z.u2,A0),"v1 cap");le(v[2],scale(z.u3,A0),"v2 cap");
 eq(sum(z.me,z.mo),minus(minus(C(b[0]),z.g),z.j0),"common degree");
 le(z.me,z.x,"even energy degree");le(z.mo,z.y,"odd energy degree");
 le(te,z.x,"Te upper");le(scale(te,rat(-1)),z.x,"Te lower");
 le(to,z.y,"To upper");le(scale(to,rat(-1)),z.y,"To lower");
 eq(sum(scale(z.g,rat(-4)),te,to),C(tau),"trace");
 le(scale(te,rat(2)),z.x,"even trace basic");
 le(sum(te,scale(z.me,rat(6525,10000)),scale(z.alpha,LN2)),z.x,"even trace strong",true);
 le(scale(to,rat(2)),sum(z.y,z.pplus),"odd trace plus");
 le(z.pplus,z.mo,"plus degree");
 if(gamma!==null)le(C(gamma),z.pplus,"plus geom");

 // Shared singular group caps at b3,b2,b1 (spectral joint-quotas theorem).
 const ng=[minus(C(b[0]),z.j0),zz[2],C(sub(b[1],b[2])),C(sub(b[0],b[1]))];
 const Eg=[z.E0,minus(scale(z.u3,A0),z.E0),scale(minus(z.u2,z.u3),A0),scale(minus(one,z.u2),A0)];
 le(z.E0,scale(z.u3,A0),"group E0 cap");
 le(minus(C(A0),z.E0),v[0],"group nil budget");
 le(scale(Eg[3],sub(b[1],b[2])),scale(Eg[2],sub(b[0],b[1])),"group mean fixed");
 // Common group values
 for(let j=0;j<3;j++){
  le(minus(minus(C(rat(1,8)),scale(z.g,rat(2))),scale(zz[j],rat(4,q[j]))),z.alpha,"alpha_"+j,true);
  le(minus(scale(minus(C(rat(1,16)),z.g),rat(q[j])),scale(zz[j],rat(2))),z.V,"V_"+j,true);
 }
 le(sum(z.V,scale(z.alpha,rat(276,100))),scale(z.x,div(rat(1439,1000),LN2)),"scalar",true);
 le(sum(z.V,scale(z.alpha,rat(9818,1000)),scale(sum(te,z.me),div(rat(5),LN2))),scale(z.x,div(rat(775,100),LN2)),"joint scalar",true);
 // All-root / even-only perspective logs via linear tangents
 const M=sum(z.me,z.mo);
 for(let t of [rat(4,5),rat(1),rat(11,10),rat(12,10),rat(13,10),rat(14,10),rat(15,10),rat(2)]){
  const LC=mul(t,sub(log(t),rat(1)));
  le(scale(z.alpha,mul(sc(t,2),LN2)),sum(Senergy,scale(M,LC)),"norm tangent all",true);
  le(scale(z.alpha,mul(sc(t,2),LN2)),sum(z.x,scale(z.me,LC)),"norm tangent even",true);
 }
 // Common discriminant and D1 skew
 le(z.eta0,C(eta),'eta split');
 le(z.B,sum(scale(z.L1,rat(2)),scale(z.p0,sc(LN2,4)),scale(z.eta0,rat(1,16))),"glue");
 for(let rho of [1,2,4,8,16,32,64,128,256,512]){
  le(minus(scale(z.p0,add(rat(1),log(rat(rho)))),scale(z.eta0,rat(rho))),scale(z.L1,rat(2)),"skew tangent");
 }
 for(let pp of [rat(0),rat(1,50),rat(1,10),rat(1,2)]){let t=add(b[0],pp);le(sum(C(sub(mul(t,log(t)),mul(add(rat(1),log(t)),pp))),scale(z.p0,add(rat(1),log(t)))),z.B,"rank-M tangent");}
 // Need modest bounds for free variables, all are obvious except B/p0/L1 which already upper via U1 etc.
 le(z.slack,C(rat(1)),"slack cap");
 // Use exact point raw fU upper (safe necessary relaxation).
 let U=b.map((bj,j)=>fU(j+1,bj,eta,tau)),F=b.map((bj,j)=>fF(j+1,bj,eta,tau));
 // coarse filters before optional fixed gamma sharper filter
 for(let j=0;j<3;j++){le(C(rqs[j]),C(point(F[j])),"filtered coarse"+j,true);}
 // add log rules for unfiltered variational constraints at finite tilt choices (and dynamically later)
 let rulespec=[];
 function addRaw(j,ts){
  let bj=b[j],l=ell[j],mus=ts.map(log),lhs=scale(zz[j],mus.reduce(add,rat(0)));
  if(j===0)lhs=sum(lhs,scale(z.L1,rat(2)));
  let terms=ts.map((t,i)=>[bj,sum(u[j],scale(v[i],div(sub(t,rat(1)),A0)))]);
  logRule(lhs,C(sc(sub(point(U[j]),rqs[j]),2)),terms,"raw"+j+":"+ts.map(x=>midI(x)).join(","));
 }
 function addNested(j,ts){
  if(j===0)return;
  const bj=b[j],mus=ts.map(log),lhs=sum(scale(z.L1,rat(2)),scale(z.eta0,rat(-j,16)),...mus.map((mu,i)=>scale(zz[i],mu)));
  let base=sc(sub(point(U[j]),rqs[j]),2);
  base=add(base,mul(sc(LN2,4),ell[j])); // eta0 term retained in lhs
  // sum b_i ln(A0/b_i) - (j+1)b_j ln(A0/b_j)
  for(let i=0;i<=j;i++)base=add(base,mul(b[i],log(div(A0,b[i]))));
  base=sub(base,sc(mul(bj,log(div(A0,bj))),j+1));
  let terms=ts.map((t,i)=>[b[i],sum(u[i],scale(v[i],div(sub(t,rat(1)),A0)))]);
  logRule(lhs,C(base),terms,"nested"+j+":"+ts.map(x=>midI(x)).join(","));
 }
 function addFirstJoint(t0,t1,t2){
  // tilts t0>=t1>=t2>=1 on bottom l2,l3 and total J1
  let m0=log(t0),m1=log(t1),m2=log(t2);
  let lhs=sum(scale(z.j0,m2),scale(z.L1,rat(2)),C(add(mul(sub(m1,m2),ell[2]),mul(sub(m0,m1),ell[1]))));
  let arg=sum(one,scale(v[0],div(sub(t2,rat(1)),A0)),scale(minus(one,z.u3),sub(t1,t2)),scale(minus(one,z.u2),sub(t0,t1)));
  logRule(lhs,C(sc(sub(point(U[0]),rqs[0]),2)),[[b[0],arg]],"joint1:"+[t0,t1,t2].map(x=>midI(x)).join(","));
 }
 function addCommonM1(t){
  let mu=log(t),lhs=sum(scale(z.B,rat(-1)),scale(z.j0,mu),scale(z.p0,add(rat(1),log(b[0]))));
  let base=C(neg(mul(b[0],log(b[0])))),arg=sum(one,scale(sum(z.v0,C(eta)),sub(t,rat(1))));
  logRule(lhs,base,[[b[0],arg]],"commonM1:"+midI(t));
 }
 function addCommon(j,ts) {
  if(j===0||b[j][0]<rat(3,5)[1])return;
  // choose all e^mu <=3/2 to guarantee monotone rank condition
  let bj=b[j],mus=ts.map(log),lhs=sum(scale(z.B,rat(-2)),scale(zz[j],mus.reduce(add,rat(0))));
  // B >= .5[(j+1)b ln b + z sum mu - b sum ln(a_i+c_i*(tilt-1))]
  let base=C(sc(mul(bj,log(bj)),-(j+1)));
  let terms=ts.map((t,i)=>{
    let total=scale(u[j-1],A0),nil=v[i];
    if(i===j){total=sum(total,C(eta));nil=sum(nil,C(eta))}
    return [bj,sum(total,scale(nil,sub(t,rat(1))))];
  });
  logRule(lhs,base,terms,"common"+j+":"+ts.map(x=>midI(x)).join(","));
 }
 let tilts=[rat(1),rat(3,2),rat(2),rat(3)];
 for(let t of tilts)addCommonM1(t);
 for(let j=0;j<3;j++)for(let t of tilts){let ts=Array(j+1).fill(t);addRaw(j,ts);addNested(j,ts); if(j>=1&&t[1]<=rat(3,2)[0])addCommon(j,ts);}
 for(let a of [rat(1),rat(3,2),rat(2)])for(let b0 of [a,rat(3)]){if(b0[0]<a[1])continue;addFirstJoint(b0,b0,a);addFirstJoint(b0,a,a)}
 // Optional fixed gamma: stronger +1 filter raw at beta and extra entropy. Need valid exact stack upper.
 if(gamma!==null)for(let j=0;j<3;j++){
  let beta=sub(b[j],gamma),D=sub(add(A0,b[j]),sc(tau,2)),Arem=sub(A0,gamma);
  if(beta[0]<=0n||D[0]<=0n||Arem[0]<=0n){le(C(rat(1)),C(rat(0)),"empty filtered domain");continue}
  let zb=div(rat(1),beta),sq=sqrt(zb),Sg=add(sqrt(mul(A0,add(rat(16),mul(sub(add(A0,sc(tau,8)),sc(gamma,9)),zb)))),mul(eta,sq));
  // if radical impossible we can omit this optional bound; sqrt clamps lower only, hi negative throws.
  let L=point(sc(add(point(Sg[1]),sqrt(add(mul(point(Sg[1]),point(Sg[1])),mul(sc(EULER,64),eta)))),1,2)[1]);
  let raw=mul(beta,add(add(add(add(add(log(L),sub(div(Sg,L),rat(1))),div(mul(sc(EULER,8),eta),mul(L,L))),sc(log(zb),j+3,2)),sc(log(Arem),j+1,2)),sc(log(D),1,2)));
  let ub=min(raw[1],F[j]); // F[j] coarse no defect; if using variational defect, must use raw not min with a different bound
  le(C(rqs[j]),C(point(ub)),"filtered actual rank"+j,true);
  let xi=minus(Aenergy,Senergy);
  for(let t of tilts){let mu=log(t),lhs=scale(minus(z.pplus,C(gamma)),mu),arg=sum(one,scale(xi,div(sub(t,rat(1)),D)));logRule(lhs,C(sc(sub(raw,rqs[j]),2)),[[beta,arg]],"filtered nil1"+j+":"+midI(t));}
 }
 // all logs positive (relax >=0)
 for(let rule of logs){for(let [w,arg] of rule.terms){let d=scale(arg,rat(-1));rows.push({a:d.slice(0,N).map(v=>v[0]),b:-d[N][0],name:"log domain"});}anchored(rule)}

 // Candidate-dependent affine duals of group log-volume caps, exact for any nonnegative multipliers.
 function dualGroup(zv,groups,t,final=false){
   let nn=groups.map(i=>Math.max(0,evFloat(ng[i],zv))),ee=groups.map(i=>Math.max(0,evFloat(Eg[i],zv))),bv=Math.max(0,evFloat(v[t],zv)),et=midI(eta),tot=nn.reduce((a,b)=>a+b,0);
   let cap=ee.map((x,k)=>x+(final&&tot>0?et*nn[k]/tot:0)),budget=bv+(final?et:0),nils=groups.map(i=>i>=1);
   let mu=0,need=cap.reduce((a,b,i)=>a+(nils[i]&&nn[i]>1e-12?b:0),0);
   if(need>budget+1e-12){let lo=0,hi=1e6;for(let i=0;i<50;i++){let m=(lo+hi)/2,su=cap.reduce((a,b,k)=>a+(nils[k]?Math.min(b,nn[k]/m):0),0);if(su>budget)lo=m;else hi=m}mu=hi}
   let lam=groups.map((g,k)=>{let eg=nils[k]&&mu>0?Math.min(cap[k],nn[k]/mu):cap[k];return Math.max(0,nn[k]/Math.max(1e-9,eg)-(nils[k]?mu:0))});
   let toRat=x=>rat(Math.max(1,Math.round(Math.min(1e8,Math.max(0,x))*1e6)),1000000);
   let mui=mu===0?rat(0):toRat(mu),li=lam.map(toRat);
   // λ,μ exact nonnegative, α>0 by tiny λ if necessary; no optimality assumption.
   let H=scale(v[t],mui);
   for(let k=0;k<groups.length;k++){let g=groups[k];H=sum(H,scale(Eg[g],li[k]),scale(ng[g],neg(add(rat(1),log(add(li[k],g>=1?mui:rat(0)))))));}
   if(final)H=sum(H,C(mul(eta,add(mui,li.reduce((a,b)=>a[1]>b[1]?a:b)))));
   return H;
 }

 function dualM1Split(zv){
  let p=Math.max(0,evFloat(z.p0,zv)),u0=Math.max(0,evFloat(z.eta0,zv)),et=midI(eta),budget=Math.max(0,et-u0);
  let nn=ng.map(n=>Math.max(0,evFloat(n,zv))),ee=Eg.map(e=>Math.max(0,evFloat(e,zv)));
  let lo=0,hi=1e8;for(let k=0;k<64;k++){let m=(lo+hi)/2,need=nn.reduce((a,n,i)=>a+Math.max(0,n/m-ee[i]),0);if(need>budget)lo=m;else hi=m}
  let lam=nn.map((n,i)=>Math.max(1e-6,n/Math.max(1e-9,Math.max(ee[i],n/hi))));
  let toRat=x=>rat(Math.max(1,Math.round(Math.min(1e8,Math.max(0,x))*1e6)),1000000);
  let aa=lam.map(toRat),ap=toRat(p/Math.max(1e-9,u0)),amax=aa.reduce((a,b)=>a[1]>b[1]?a:b);
  let H=sum(scale(z.eta0,ap),scale(z.p0,neg(add(rat(1),log(ap)))),scale(minus(C(eta),z.eta0),amax));
  for(let i=0;i<4;i++)H=sum(H,scale(Eg[i],aa[i]),scale(ng[i],neg(add(rat(1),log(aa[i])))));
  return H;
 }
 function groupCuts(zv,eps){
   let added=0,maxv=0;
   function maybe(lhs,rhs,name){let viol=evFloat(minus(lhs,rhs),zv)+zv[N-1];maxv=Math.max(maxv,viol);if(viol>eps){le(lhs,rhs,name,true);added++;}}
   // nested determinant restoration with simultaneous shared singular-group caps
   let Ht=[dualGroup(zv,[0,1,2,3],0),dualGroup(zv,[0,1,2],1),dualGroup(zv,[0,1],2)];
   for(let j=0;j<3;j++){
    let base=add(sc(sub(point(U[j]),rqs[j]),2),mul(sc(LN2,4),ell[j]));
    base=sub(base,sc(mul(b[j],log(div(A0,b[j]))),j+1));
    maybe(sum(scale(z.L1,rat(2)),scale(z.eta0,rat(-j,16))),sum(C(base),...Ht.slice(0,j+1)),"joint groups nested"+j);
   }
   // common discriminant retained top groups plus tail, final F with shared eta increments.
   for(let j=1;j<3;j++){let groups=j===1?[0,1,2]:[0,1],Hs=[];
    for(let i=0;i<=j;i++)Hs.push(dualGroup(zv,groups,i,i===j));
    let pluslog=max(0n,log(div(rat(1),b[j]))[1]),tail=sc(mul(sub(b[j-1],b[j]),point(pluslog)),j+1);
    maybe(scale(z.B,rat(-2)),sum(C(tail),...Hs),"joint groups common"+j);
    // Partial-layer common denominator with restored lower-rank factors and retained final F groups.
    if(b[j][0]>=rat(1,16)[1]){
     const base=C(mul(sc(LN2,4),ell[j]));
     maybe(sum(scale(minus(z.L1,z.B),rat(2)),scale(z.eta0,rat(-(j-1),16))),sum(base,...Ht.slice(0,j),Hs[j]),"partial layer joint common"+j);
    }
   }
   if(b[0][0]>=S){maybe(scale(z.B,rat(-1)),dualGroup(zv,[0,1,2,3],0,true),"joint groups commonM1");maybe(scale(z.B,rat(-1)),dualM1Split(zv),"M1 split p0 eta0");}
   return {added,maxv};
 }

 function graphUpper(j,zv){
  if(eta[0]<=1000n)return C(point(U[j]));
  let h=point(max(0n,min(eta[0]-1000n,BigInt(Math.floor(Math.max(0,zv[names.indexOf("eta0")])*1e9)))));
  let bj=b[j],zb=div(rat(1),bj),sq=sqrt(zb),rem=sub(eta,h),groot=sqrt(mul(eta,rem));
  if(groot[0]<=0n)return C(point(U[j]));
  let Sbase=sqrt(mul(A0,add(rat(16),mul(add(A0,sc(tau,8)),zb))));
  let Sa=add(Sbase,mul(groot,sq)),der=neg(div(mul(eta,sq),sc(groot,2)));
  let L=point(sc(add(point(Sa[1]),sqrt(add(mul(point(Sa[1]),point(Sa[1])),mul(sc(EULER,64),eta)))),1,2)[1]);
  let con=mul(bj,add(add(add(add(log(L),sub(div(sub(Sa,mul(der,h)),L),rat(1))),div(mul(sc(EULER,8),eta),mul(L,L))),sc(log(bj),-(j+2),2)),sc(log(A0),j+1,2)));
  let slope=add(rat(1,32),mul(bj,div(der,L)));
  return sum(C(con),scale(z.eta0,slope));
 }
 function adapt(zv,eps=1e-8){
  // add optimal or clipped per-factor variational tilts at approximate point.
  let tRat=x=>rat(Math.round(Math.max(1,Math.min(20,x))*1000000),1000000);
  let jb=zv[names.indexOf("j0")],vb=[zv[names.indexOf("v0")],zv[names.indexOf("v1")],zv[names.indexOf("v2")]],ub=[1,zv[names.indexOf("u2")],zv[names.indexOf("u3")]];
  let bb=b.map(midI),ee=midI(eta),aa=midI(A0),el=ell.map(midI),zj=el.map(x=>jb-x);
  function opt(p,c){if(p<=c||p<=0||c>=1)return 1;if(c<=0||p>=1)return 20;return p*(1-c)/(c*(1-p))}

  // Adaptive exact convex tangent of skew and rank-M bridge at candidate.
  let pnow=Math.max(0,zv[names.indexOf("p0")]),enow=Math.max(0,zv[names.indexOf("eta0")]),Ln=zv[names.indexOf("L1")],Bn=zv[names.indexOf("B")],extraCuts=0;
  if(pnow>0 && pnow*Math.log(pnow/Math.max(1e-15,enow))>2*Ln+eps){
    let rho=rat(Math.round(Math.min(1e8,Math.max(1,pnow/Math.max(1e-12,enow)))*1e6),1000000);
    le(minus(scale(z.p0,add(rat(1),log(rho))),scale(z.eta0,rho)),scale(z.L1,rat(2)),"adaptive skew");extraCuts++;
  }
  let tr=bb[0]+pnow;
  if(tr*Math.log(tr)>Bn+eps){let pp=rat(Math.round(pnow*1e6),1000000),tt=add(b[0],pp);le(sum(C(sub(mul(tt,log(tt)),mul(add(rat(1),log(tt)),pp))),scale(z.p0,add(rat(1),log(tt)))),z.B,"adaptive rankM");extraCuts++;}
  let old=logs.length,graphs=b.map((_,j)=>graphUpper(j,zv));
  addCommonM1(tRat(opt((jb+zv[names.indexOf('p0')])/(bb[0]+zv[names.indexOf('p0')]),vb[0]+ee)));
  for(let j=0;j<3;j++){
    addRaw(j,Array.from({length:j+1},(_,i)=>tRat(opt(zj[j]/bb[j],vb[i]/(aa*ub[j])))));
    if(j>0)addNested(j,Array.from({length:j+1},(_,i)=>tRat(opt(zj[i]/bb[i],vb[i]/(aa*ub[i])))));
    if(j>0&&bb[j]>=.6)addCommon(j,Array.from({length:j+1},(_,i)=>tRat(Math.min(1.5,opt(zj[j]/bb[j],(vb[i]+(i===j?ee:0))/(aa*ub[j-1]+(i===j?ee:0)))))));
  }
  // For joint 4 groups, choose a monotone tilt by rank/energy ratios if possible.
  let cnt=[el[1],el[2]-el[1],jb-el[2],bb[0]-jb],en=[1-ub[1],ub[1]-ub[2],vb[0]/aa-(1-ub[2]),1-vb[0]/aa];
  if(cnt.every(x=>x>1e-8)&&en.every(x=>x>1e-8)){let rr=cnt.map((c,i)=>c/en[i]);let base=rr[3],ts=rr.slice(0,3).map(x=>Math.max(1,x/base));ts[1]=Math.max(ts[1],ts[2]);ts[0]=Math.max(ts[0],ts[1]);addFirstJoint(...ts.map(tRat))}
  for(let i=old;i<logs.length;i++){let rule=logs[i];for(let [w,arg] of rule.terms){let d=scale(arg,rat(-1));rows.push({a:d.slice(0,N).map(v=>v[0]),b:-d[N][0],name:"log domain dynamic"})}}
  let bad=extraCuts,worst=0,details=[];
  for(let rule of logs){
    let args=rule.terms.map(([w,arg])=>evFloat(arg,zv));
    let val=evFloat(rule.lhs,zv)+zv[N-1]-evFloat(rule.base,zv)-rule.terms.reduce((a,[w,arg],i)=>a+midI(w)*Math.log(Math.max(1e-12,args[i])),0);
    worst=Math.max(worst,val);
    if(val>eps){let an=args.map(x=>rat(Math.round(Math.max(1e-6,x)*1000000),1000000));tangent(rule,an,"@cut");bad++;details.push([rule.name,val])}
    let tr=rule.name.startsWith("raw")?Number(rule.name[3]):rule.name.startsWith("nested")?Number(rule.name[6]):rule.name.startsWith("joint1")?0:-1;
    if(tr>=0&&tr<3){
      let extra=scale(minus(graphs[tr],C(point(U[tr]))),rat(2));
      let vg=val-evFloat(extra,zv);
      worst=Math.max(worst,vg);
      if(vg>eps){let an=args.map(x=>rat(Math.round(Math.max(1e-6,x)*1000000),1000000));tangent(rule,an,"@graph",extra);bad++;details.push([rule.name+"graph",vg]);}
    }
  }
  let gc=groupCuts(zv,eps);bad+=gc.added;worst=Math.max(worst,gc.maxv);if(gc.added)details.push(['joint groups',gc.maxv]);
  return {bad,worst,details};
 }
 return {rows,logs,dom,adapt,outer:o,U:U.map(String),F:F.map(String)};
}


function simplex(A,b,c){
 let m=b.length,n=c.length,N=Array(n+1),B=Array(m),D=Array.from({length:m+2},()=>new Float64Array(n+2));
 for(let i=0;i<m;i++){for(let j=0;j<n;j++)D[i][j]=A[i][j];B[i]=n+i;D[i][n]=-1;D[i][n+1]=b[i]}
 for(let j=0;j<n;j++){N[j]=j;D[m][j]=-c[j]}N[n]=-1;D[m+1][n]=1;
 function pivot(r,s){let inv=1/D[r][s];for(let i=0;i<m+2;i++)if(i!==r&&Math.abs(D[i][s])>1e-14){let f=D[i][s]*inv;for(let j=0;j<n+2;j++)if(j!==s)D[i][j]-=D[r][j]*f;D[i][s]=-f}
  for(let j=0;j<n+2;j++)if(j!==s)D[r][j]*=inv;D[r][s]=inv;[B[r],N[s]]=[N[s],B[r]];
 }
 function run(phase){let x=phase===1?m+1:m;for(let it=0;it<5000;it++){let s=-1;for(let j=0;j<=n;j++){if(phase===2&&N[j]===-1)continue;if(s===-1||D[x][j]<D[x][s]-1e-9||(Math.abs(D[x][j]-D[x][s])<1e-9&&N[j]<N[s]))s=j}
  if(D[x][s]>=-1e-9)return true;
  let r=-1;for(let i=0;i<m;i++){if(D[i][s]<=1e-9)continue;if(r===-1||D[i][n+1]/D[i][s]<D[r][n+1]/D[r][s]-1e-9||(Math.abs(D[i][n+1]/D[i][s]-D[r][n+1]/D[r][s])<1e-9&&B[i]<B[r]))r=i}
  if(r===-1)return false;pivot(r,s)
 }throw Error("lp iter")}
 let r=0;for(let i=1;i<m;i++)if(D[i][n+1]<D[r][n+1])r=i;
 if(D[r][n+1]<-1e-9){pivot(r,n);if(!run(1)||D[m+1][n+1]<-1e-7)return {feasible:false};if(Math.abs(D[m+1][n+1])>1e-7)return {feasible:false};let k=B.indexOf(-1);if(k>=0){let s=0;for(let j=1;j<=n;j++)if(Math.abs(D[k][j])>Math.abs(D[k][s])+1e-9)s=j;if(Math.abs(D[k][s])>1e-9)pivot(k,s)}}
 if(!run(2))return {feasible:true,unbounded:true};let X=Array(n).fill(0);for(let i=0;i<m;i++)if(B[i]<n)X[B[i]]=D[i][n+1];return{feasible:true,x:X,obj:D[m][n+1]}
}
function solvePoint(o,maxIter=20){
 let b=buildOuter(o),hist=[],last=null;
 let c=names.map(n=>n==="slack"?1:0);
 for(let i=0;i<maxIter;i++){
  let res=simplex(b.rows.map(r=>r.a.map(v=>Number(v)/1e9)),b.rows.map(r=>Number(r.b)/1e9),c);
  if(!res.feasible)return {status:"numeric-infeasible",hist,outer:o,rows:b.rows};
  if(res.unbounded)return {status:"unbounded",hist,outer:o};
  let adapt=b.adapt(res.x,1e-7),data={iter:i,slack:res.obj,worst:adapt.worst,added:adapt.bad,rows:b.rows.length};
  hist.push(data);last=res;
  if(adapt.bad===0)break;
 }
 return {status:"numeric-candidate",outer:o,hist,x:last.x,labels:names,logs:b.logs.length,U:b.U,F:b.F,builder:b};
}

const fixedOuter={"b":[1117421000,1075409000,1045990000],"e":48738000,"t":214839000,"gamma":84621000};
const CERT={"ok":true,"obj":0.00023653473359924444,"support":[{"i":1,"name":"energy","y":["2473196041628116357420812311621116588834535271304478948950245962113715453231431431139029","17140687770126553185256366840677382174012953141784089845405140724925108656001697815957937"],"a":["16000000000","1000000000","1000000000","1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1000000000"],"b":"951262000"},{"i":14,"name":"bottom nil1","y":["421177160908937773600716767185932209328783923915208190223463333073721753968171510834000","17140687770126553185256366840677382174012953141784089845405140724925108656001697815957937"],"a":["0","0","0","-1000000000","1000000000","0","0","-951262000","0","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-951262000"},{"i":15,"name":"bottom nil2","y":["238831976106093648415153426598172486497093229195971394576472965395815613503117454693000","17140687770126553185256366840677382174012953141784089845405140724925108656001697815957937"],"a":["0","0","0","-1000000000","0","1000000000","0","0","-951262000","0","0","0","0","0","0","0","0","0","0","0","0","0"],"b":"-951262000"},{"i":19,"name":"common degree-","y":["6830444921437163142069620547329817285746378051574127136276062576310694085014856793417087","102844126620759319111538201044064293044077718850704539072430844349550651936010186895747622"],"a":["-1000000000","0","0","0","0","0","-1000000000","0","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0","0","0"],"b":"-1117421000"},{"i":21,"name":"odd energy degree","y":["6830444921437163142069620547329817285746378051574127136276062576310694085014856793417087","102844126620759319111538201044064293044077718850704539072430844349550651936010186895747622"],"a":["0","0","-1000000000","0","0","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0","0","0"],"b":"0"},{"i":24,"name":"To upper","y":["8008731328331535002455253322396882247260833576252746557425413196371598634373731793417087","102844126620759319111538201044064293044077718850704539072430844349550651936010186895747622"],"a":["0","0","-1000000000","0","0","0","0","0","0","0","0","0","1000000000","0","0","0","0","0","0","0","0","0"],"b":"1000000000"},{"i":27,"name":"trace-","y":["8008731328331535002455253322396882247260833576252746557425413196371598634373731793417087","102844126620759319111538201044064293044077718850704539072430844349550651936010186895747622"],"a":["4000000000","0","0","0","0","0","0","0","0","0","0","-1000000000","-1000000000","0","0","0","0","0","0","0","0","0"],"b":"-2214839000"},{"i":29,"name":"even trace strong","y":["1695376125027873180410982410168438793545979172199452404531439741094826689725000000000000","51422063310379659555769100522032146522038859425352269536215422174775325968005093447873811"],"a":["0","-1000000000","0","0","0","0","0","0","0","652500000","0","1000000000","0","693147176","0","0","0","0","0","0","0","1000000000"],"b":"1000000000"},{"i":34,"name":"group nil budget","y":["520202634202904790473977081484229185739667227194742787569207900223593634011647879013850","17140687770126553185256366840677382174012953141784089845405140724925108656001697815957937"],"a":["0","0","0","-1000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","-1000000000","0","0"],"b":"-951262000"},{"i":36,"name":"alpha_0","y":["7169878736691388799868624679640387601971364573925111906282524730019734091099623012000000","51422063310379659555769100522032146522038859425352269536215422174775325968005093447873811"],"a":["-2000000000","0","0","0","0","0","-117647059","0","0","0","0","0","0","-1000000000","0","0","0","0","0","0","0","1000000000"],"b":"-125000000"},{"i":37,"name":"V_0","y":["1353445890313921022372645914089551091071554661958939593193004127845024700606616950000000","51422063310379659555769100522032146522038859425352269536215422174775325968005093447873811"],"a":["-34000000000","0","0","0","0","0","-2000000000","0","0","0","0","0","0","0","-1000000000","0","0","0","0","0","0","1000000000"],"b":"-2125000000"},{"i":42,"name":"scalar","y":["1033351967658200767083313103129038260731708924136104443558198761252021633274079650000000","51422063310379659555769100522032146522038859425352269536215422174775325968005093447873811"],"a":["0","-2076038178","0","0","0","0","0","0","0","0","0","0","0","2760000000","1000000000","0","0","0","0","0","0","1000000000"],"b":"0"},{"i":43,"name":"joint scalar","y":["320093922655720255289332810960512830339845737822835149634805366593003067332537300000000","51422063310379659555769100522032146522038859425352269536215422174775325968005093447873811"],"a":["0","-11180886641","0","0","0","0","0","0","0","7213475095","0","7213475095","0","9818000000","1000000000","0","0","0","0","0","0","1000000000"],"b":"7213475252"},{"i":61,"name":"glue","y":["848275702740893345344603707044044094799424677391240780535999576048453426025499874000000","17140687770126553185256366840677382174012953141784089845405140724925108656001697815957937"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","-2000000000","-2772588764","1000000000","0","0","-62500000","0"],"b":"0"},{"i":217,"name":"adaptive skew","y":["100077362392222286447163918743783152763882008787471896178046549021586576269505518000000","2448669681446650455036623834382483167716136163112012835057877246417872665143099687993991"],"a":["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","-2000000000","1458055022","0","0","0","-1580996000","0"],"b":"0"},{"i":270,"name":"M1 split p0 eta0","y":["172555274321946269523806174683613992993603146360915145885272289462503751935550882000000","17140687770126553185256366840677382174012953141784089845405140724925108656001697815957937"],"a":["0","0","0","0","0","0","662010094","1253413250","604737229","0","0","0","0","0","0","0","1458055022","-1000000000","0","662205000","1740022000","1000000000"],"b":"2544969161"},{"i":316,"name":"raw1:1.648572,1.777095@graph","y":["340035972143910553920005867597185898977135052556345978400774402549391480879187500000000","17140687770126553185256366840677382174012953141784089845405140724925108656001697815957937"],"a":["0","0","0","-538217337","-617037356","0","1074889456","-1544735882","0","0","0","0","0","0","0","0","0","0","0","0","410696178","1000000000"],"b":"-1280033905"},{"i":318,"name":"raw2:1.522812,1.644424,1.756577@graph","y":["397559506050863958615004473407440011320561383129241260617176247292330740749750000000000","17140687770126553185256366840677382174012953141784089845405140724925108656001697815957937"],"a":["0","0","0","-451571067","-531649377","-600745228","1481315809","0","-2361759944","0","0","0","0","0","0","0","0","0","0","0","403431112","1000000000"],"b":"-1939411064"},{"i":320,"name":"joint1:3.113791,2.5072,1.756577@graph","y":["1548817239486449350474751138250526164146598738903544053782325419199559459912038500000000","17140687770126553185256366840677382174012953141784089845405140724925108656001697815957937"],"a":["0","0","0","-600745279","0","0","563367023","458177060","566968911","0","0","0","0","0","0","2000000000","0","0","0","0","420890162","1000000000"],"b":"1164616997"},{"i":322,"name":"M1 split p0 eta0","y":["675720428418947075820797532360430101805821531030325634650727286585949674089948992000000","17140687770126553185256366840677382174012953141784089845405140724925108656001697815957937"],"a":["0","0","0","0","0","0","563366584","-1","271784114","0","0","0","0","0","0","0","1596661055","-1000000000","0","600745000","-135560000","1000000000"],"b":"807466858"}],"rhs":["-1737569950163094871630089010375143228231132232956198416435988426215417507855172605176399088000","7346009044339951365109871503147449503148408489336038505173631739253617995429299063981973"],"left":[["23652910816679327076555825630205646605110194498293083038399137159758627992841507186933007500000000","17140687770126553185256366840677382174012953141784089845405140724925108656001697815957937"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["0","1"],["9465266676165934907450143803916288950631739479965665521353179182804987288143859609139029000000000","17140687770126553185256366840677382174012953141784089845405140724925108656001697815957937"]]};
function gcd2(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a}
function require(ok,what){if(!ok)throw Error(what)}
let ans=solvePoint(fixedOuter,6);
require(ans.status==="numeric-infeasible","expected proposal path");
let den=1n;
for(let row of CERT.support){let q=BigInt(row.y[1]);require(q>0n&&BigInt(row.y[0])>=0n,"negative multiplier");den=den/gcd2(den,q)*q}
let lhs=names.map(()=>0n),rhs=0n;
for(let row of CERT.support){
 let a=ans.rows[row.i]; require(a.name===row.name,"row name");require(a.b===BigInt(row.b),"row rhs");
 require(a.a.length===row.a.length&&a.a.every((x,j)=>x===BigInt(row.a[j])),"row coefficient");
 let w=BigInt(row.y[0])*(den/BigInt(row.y[1]));
 for(let j=0;j<lhs.length;j++)lhs[j]+=w*a.a[j];rhs+=w*a.b;
}
require(lhs.every(x=>x>=0n)&&rhs<0n,"strict dual signs");
require(BigInt(CERT.rhs[0])*den===rhs*BigInt(CERT.rhs[1]),"rhs identity");
for(let j=0;j<lhs.length;j++)require(BigInt(CERT.left[j][0])*den===lhs[j]*BigInt(CERT.left[j][1]),"lhs identity");
let gg=gcd2(rhs,den);
const out={ok:true,outer:fixedOuter,rows:ans.rows.length,dual: CERT.support.length,positiveLeft:lhs.filter(x=>x>0n).length,zeroLeft:lhs.filter(x=>x===0n).length,rhs:[String(rhs/gg),String(den/gg)],hist:ans.hist,hasGammaRow:CERT.support.some(r=>/filtered|plus geom/.test(r.name))};
if(typeof console!=="undefined")console.log(JSON.stringify(out));else text(JSON.stringify(out));
