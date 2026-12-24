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

function check(v,m){if(!v)throw Error(m)}
check(18n*S<200n*3n**25n,"ln tail");
check(LN2[0]>rat(6931,10000)[1],"ln2 lower");
const PARAM={"alpha":[4909,1000],"beta":[775,100],"lambda":[5,1],"nu":[5,1],"polys":[[0,1],[-1,1],[1,0,1],[1,-1,1],[1,-1,1,-1,1],[1,-1,2,-2,1]],"coeff":[[4909,1000],[2,1],[3483,100000],[74208,100000],[3281,100000],[27821,100000]]};
const BETA=rat(...PARAM.beta),LAM=rat(...PARAM.lambda),NU=rat(...PARAM.nu),POLYS=PARAM.polys,COEFF=PARAM.coeff;
const R0=rat(1,4),RL=rat(4);
function pAbs(P,r){let a=rat(0);for(let k=P.length-1;k>=0;k--)a=add(mul(a,r),rat(Math.abs(P[k])));return a}
function radialUpper(r){
 let ret=add(add(log(add(rat(4),r)),sc(log(mul(r,r)),...COEFF[0])),add(mul(LAM,r),NU));
 for(let i=1;i<POLYS.length;i++)ret=add(ret,sc(log(pAbs(POLYS[i],r)),2*COEFF[i][0],COEFF[i][1]));
 return ret;
}
check(LAM[0]>=0n&&NU[0]>=0n&&BETA[0]>0n,"parameters positive");
check(radialUpper(R0)[1]<0n,"small tail");
let gradient=add(rat(1),rat(2*COEFF[0][0],COEFF[0][1]));
for(let i=1;i<POLYS.length;i++)gradient=add(gradient,rat(2*COEFF[i][0]*(POLYS[i].length-1),COEFF[i][1]));
check(radialUpper(RL)[1]<mul(BETA,mul(RL,RL))[0],"large tail start");
check(sc(mul(BETA,RL),2)[0]>add(div(gradient,RL),LAM)[1],"large tail gradient");
function polyterm(px,pu,c){return new Map([[px*100+pu,c]])}
function polyadd(A,B){let R=new Map(A);for(let [k,v] of B)R.set(k,(R.get(k)||0)+v);return R;}
function polyscale(A,c,px=0,pu=0){return new Map([...A].map(([k,v])=>[k+px*100+pu,v*c]));}
let SS=[polyterm(0,0,2),polyterm(0,1,2)];
for(let k=2;k<=10;k++)SS.push(polyadd(polyscale(SS[k-1],2,0,1),polyscale(SS[k-2],-1,1,0)));
function mag2(P){let R=new Map();for(let i=0;i<P.length;i++){if(P[i])R=polyadd(R,polyterm(i,0,P[i]*P[i]));for(let j=0;j<i;j++)if(P[i]*P[j])R=polyadd(R,polyscale(SS[i-j],P[i]*P[j],j,0));}return [...R].filter(k=>k[1]!==0).map(([k,v])=>[Math.floor(k/100),k%100,v]);}
let MAG=POLYS.slice(1).map(mag2);
function square(a){if(a[0]>=0n)return mul(a,a);if(a[1]<=0n)return mul(neg(a),neg(a));return [0n,ce(max(a[0]*a[0],a[1]*a[1]),S)]}
function powers(X,U){let px=[rat(1),X],pu=[rat(1),U],U2=square(U);for(let i=2;i<=6;i++){px.push(mul(px[i-1],X));if(i%2===0)pu.push(mul(pu[i-2],U2));else pu.push(mul(pu[i-1],U));}return [px,pu]}
function evalmag(P,px,pu){let a=rat(0);for(let [i,j,v] of P)a=add(a,sc(mul(px[i],pu[j]),v));return a}
function dpoly(P,k){return P.filter(v=>v[k]>0).map(v=>{let w=v.slice();w[2]*=w[k];w[k]--;return w})}
const ALLMAG=[[[0,0,16],[1,0,1],[0,1,8]],[[1,0,1]],...MAG],ALLCOEFF=[[1,2],COEFF[0],...COEFF.slice(1)],DERX=ALLMAG.map(P=>dpoly(P,0)),DERU=ALLMAG.map(P=>dpoly(P,1));
function absup(a){return max(a[1],-a[0])}
function prune(X,U){
 let [px,pu]=powers(X,U),xc=fl(X[0]+X[1],2n),uc=fl(U[0]+U[1],2n),[pxc,puc]=powers(point(xc),point(uc)),dx=max(X[1]-xc,xc-X[0]),du=max(U[1]-uc,uc-U[0]);
 let total=add(mul(LAM,U),NU),center=add(mul(LAM,point(uc)),NU),gx=neg(BETA),gu=LAM,gradOK=true;
 for(let i=0;i<ALLMAG.length;i++){
  let P=ALLMAG[i],Y=evalmag(P,px,pu),Yc=evalmag(P,pxc,puc),DX=evalmag(DERX[i],px,pu),DU=evalmag(DERU[i],px,pu);
  let err=ce(absup(DX)*dx,S)+ce(absup(DU)*du,S);
  Y[1]=min(Y[1],Yc[1]+err);Y[0]=max(Y[0],Yc[0]-err);
  if(Y[1]<=0n)return true;
  total=add(total,sc(point(lnP(Y[1])[1]),...ALLCOEFF[i]));
  if(Y[0]>0n&&Yc[1]>0n){center=add(center,sc(point(lnP(Yc[1])[1]),...ALLCOEFF[i]));
    gx=add(gx,sc(div(DX,Y),...ALLCOEFF[i]));gu=add(gu,sc(div(DU,Y),...ALLCOEFF[i]));}
  else gradOK=false;
 }
 if(total[1]<mul(BETA,X)[0])return true;
 if(!gradOK)return false;
 center=sub(center,mul(BETA,point(xc)));
 return center[1]+ce(absup(gx)*dx,S)+ce(absup(gu)*du,S)<0n;
}
let boxes=[[[mul(R0,R0)[0],mul(RL,RL)[1]],[neg(RL)[0],RL[1]]]],count=0,domain=0,passed=0,split=0;
while(boxes.length&&count<1000000){let [X,U]=boxes.pop();count++;
 let mu=sqrt(X)[1];U[0]=max(U[0],-mu);U[1]=min(U[1],mu);if(U[0]>U[1]){domain++;continue}
 X[0]=max(X[0],square(U)[0]);if(X[0]>X[1]){domain++;continue}
 if(prune(X,U)){passed++;continue}
 let wx=X[1]-X[0],wu=U[1]-U[0];if(max(wx,wu)<10n)throw Error("unresolved "+[...X,...U].map(String));
 let i=wx>wu?0:1,box=[X,U],L=box.map(a=>[...a]),R=box.map(a=>[...a]),m=fl(box[i][0]+box[i][1],2n);L[i][1]=m;R[i][0]=m;boxes.push(L,R);split++;
}
check(boxes.length===0,"unresolved boxes");
console.log(JSON.stringify({count,domain,passed,split,left:boxes.length}));
