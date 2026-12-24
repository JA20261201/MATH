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

function sq(a){let h=max(a[0]*a[0],a[1]*a[1]),l=a[0]<=0n&&a[1]>=0n?0n:min(a[0]*a[0],a[1]*a[1]);return [fl(l,S),ce(h,S)]}
const target=rat(33,100)[1]; // .305
function check(ok,msg){if(!ok)throw Error(msg)}
check(18n*S <200n*3n**25n,"log tail");
let low1=sub(sub(log(rat(4)),rat(1)),sc(log(rat(5)),1,40));check(low1[0]>target,"S<=1 tail");
let low6=sub(add(rat(4),log(rat(4))),add(add(sc(log(rat(3)),1,20),sc(log(rat(5)),1,40)),sc(log(rat(6)),27,10)));check(low6[0]>target,"S>=6 tail");
function test(s,y){
 let K=add(sub(sq(s),s),rat(1)),P=sc(mul(y,K),1,3),D=mul(K,sub(rat(1),y));
 if(P[1]<=0n||D[1]<=0n)return 0;
 let a=sub(D,rat(1)),b=sub(P,rat(1)),D2=sub(add(sq(a),sq(b)),mul(a,b));
 if(D2[1]<=0n)return 0;let D4=add(sq(a),sq(add(sub(D,P),rat(1))));if(D4[1]<=0n)return 0;
 let rhs=add(point(lnP(P[1])[1]),add(sc(point(lnP(D[1])[1]),1,5),add(sc(point(lnP(D2[1])[1]),1,20),sc(point(lnP(D4[1])[1]),1,40))));
 if(sub(sub(s,rat(2)),rhs)[0]>target)return 1;
 return -1;
}
let q=[[rat(1),rat(0)]];
// actual initial [1,6] x [0,1]
q=[[[S,6n*S],[0n,S]]];let count=0,h=[0,0],steps=0;
while(q.length&&count<500000){let b=q.pop();count++;let i=test(...b);if(i>=0){h[i]++;continue};let w=[b[0][1]-b[0][0],5n*(b[1][1]-b[1][0])],j=w[0]>=w[1]?0:1;if(w[j]<100n)throw Error(JSON.stringify({count,b:b.map(x=>x.map(String))}));let m=fl(b[j][0]+b[j][1],2n),l=b.map(x=>[...x]),r=b.map(x=>[...x]);l[j][1]=m;r[j][0]=m;q.push(l,r);steps++}
let res={count,h,steps,left:q.length};if(q.length)throw Error(JSON.stringify(res));console.log(JSON.stringify(res));
