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
const a=rat(136,100),b=rat(44,100),h=rat(35,1000),c=rat(154,100);
function value(x,left){return sub(sub(sub(sub(sub(x,rat(1)),mul(a,log(x))),mul(b,log(left?sub(rat(1),x):sub(x,rat(1))))),mul(h,log(x[1]<rat(1,2)[0]?sub(rat(1),sc(x,2)):sub(sc(x,2),rat(1))))),left?mul(c,sub(rat(1),x)):rat(0));}
function deriv(x,left){let d=sub(rat(1),div(a,x));if(left)d=add(add(d,c),div(b,sub(rat(1),x)));else d=sub(d,div(b,sub(x,rat(1))));if(x[1]<rat(1,2)[0])d=add(d,div(sc(h,2),sub(rat(1),sc(x,2))));else d=sub(d,div(sc(h,2),sub(sc(x,2),rat(1))));return d;}
let out=[];for(let [x,lo,hi,left] of [[rat(383,1000),rat(0),rat(1,2),true],[rat(537,1000),rat(1,2),rat(1),true],[rat(2209,1000),rat(1),rat(4),false]]){
 let f=value(x,left),d=deriv(x,left),m=min(add(f,mul(d,sub(lo,x)))[0],add(f,mul(d,sub(hi,x)))[0]);if(m<=0n)throw Error('tangent');out.push({x:x.map(String),m:String(m)});
}
let tail=deriv(rat(4),false),half=sub(mul(add(add(a,b),h),LN2),sc(add(c,rat(1)),1,2));if(tail[0]<=0n||half[0]<=0n)throw Error('tail/half');console.log(JSON.stringify({out,tail:tail.map(String),half:half.map(String),ln2:LN2.map(String)}));
