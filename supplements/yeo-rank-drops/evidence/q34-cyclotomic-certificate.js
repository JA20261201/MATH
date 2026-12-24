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
const BETA=rat(184,125);
function c0(a){return sc(a,33,25)}function c1(a){return sc(a,33,500)}function c2(a){return sc(a,113,2000)}
let small=add(add(log(rat(9,2)),c0(log(rat(1,4)))),add(sc(log(rat(3,2)),33,250),sc(log(rat(7,4)),113,1000)));
check(small[1]<0n,"small-tail");
let large=add(add(log(rat(6)),c0(log(rat(4)))),add(sc(log(rat(3)),33,250),sc(log(rat(7)),113,1000)));
check(large[1]<sc(BETA,4)[0]&&log(rat(4))[0]>S&&log(rat(7))[0]>S&&log(rat(3))[0]>S,"large-tail");
check(BETA[1]<sc(LN2,34,16)[0],"threshold");
function square(a){if(a[0]>=0n)return mul(a,a);if(a[1]<=0n)return mul(neg(a),neg(a));return [0n,ce(max(a[0]*a[0],a[1]*a[1]),S)]}
function prune(X,U){let A=add(add(rat(16),X),sc(U,8)),B=sub(add(X,rat(1)),sc(U,2)),C=add(sub(add(sub(square(X),X),rat(1)),sc(mul(U,add(X,rat(1))),2)),sc(square(U),4));
if(A[1]<=0n||B[1]<=0n||C[1]<=0n)return true;
let sum=add(add(sc(point(lnP(A[1])[1]),1,2),c0(point(lnP(X[1])[1]))),add(c1(point(lnP(B[1])[1])),c2(point(lnP(C[1])[1]))));
return sum[1]<mul(BETA,X)[0];
}
let boxes=[[[rat(1,4)[0],rat(4)[1]],[rat(-2)[0],rat(2)[1]]]],count=0,domain=0,passed=0,split=0;
while(boxes.length&&count<1000000){let [X,U]=boxes.pop();count++;
 let mu=sqrt(X)[1];U[0]=max(U[0],-mu);U[1]=min(U[1],mu);if(U[0]>U[1]){domain++;continue}
 X[0]=max(X[0],square(U)[0]);if(X[0]>X[1]){domain++;continue}
 if(prune(X,U)){passed++;continue}
 let wx=X[1]-X[0],wu=U[1]-U[0];
 if(max(wx,wu)<10n)throw Error("unresolved "+[...X,...U].map(String));
 let i=wx>wu?0:1,box=[X,U],L=box.map(a=>[...a]),R=box.map(a=>[...a]),m=fl(box[i][0]+box[i][1],2n);L[i][1]=m;R[i][0]=m;boxes.push(L,R);split++;
}
check(boxes.length===0,"unresolved boxes");
console.log(JSON.stringify({count,domain,passed,split,left:boxes.length}));
