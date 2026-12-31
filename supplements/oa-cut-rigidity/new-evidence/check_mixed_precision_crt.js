// Node >= 18, no dependencies, no floating-point tensor arithmetic.
function regression(){
"use strict";
const assert=(b,s)=>{if(!b)throw Error(s)};
const Z=n=>BigInt(n),mod=(a,b)=>(a%b+b)%b;
function crt(vals,mods){let x=0n,m=1n;for(let k=0;k<mods.length;k++){let a=Z(vals[k]),n=Z(mods[k]),h=0n;while(h<n&&mod(x+h*m-a,n)!==0n)h++;assert(h<n,"inconsistent residues");x+=h*m;m*=n}return x}
const coords=n=>[Math.floor(n/27),Math.floor(n/9)%3,Math.floor(n/3)%3,n%3];
const sites=Array.from({length:81},(_,i)=>i).filter(i=>{let [a,b,c,e]=coords(i);return c===(a+b)%3&&e===(2*a+b)%3});
function build(d,Q,parts,rr,j){
  const mods=[d,...parts],r=9-j,M=Z(d)*Z(Q);
  assert(parts.reduce((z,x)=>z*x,1)===Q,"wrong factorization");
  const terms=mods.map(m=>sites.map((index,i)=>[coords(index),d+rr[i]]).filter(x=>x[1]%m!==0)); 
  assert(terms.every(a=>a.length<=r),"too many local terms");
  const factors=Array.from({length:r},(_,i)=>Array.from({length:4},(_,k)=>Array.from({length:3},(_,v)=>crt(terms.map(T=>i<T.length&&v===T[i][0][k]?(k===0?T[i][1]:1):0),mods))));
  const X=[];let actual=0;for(let n=0;n<81;n++){const co=coords(n),ci=sites.indexOf(n),v=factors.reduce((a,F)=>a+F.reduce((p,ax,k)=>p*ax[co[k]],1n),0n),bi=ci<0?0:d+rr[ci];assert(mod(v-Z(bi),M)===0n,"bad grid");X.push(v);actual+=ci<0?0:rr[ci]**2}
  const p=Array.from({length:parts[0]-1},(_,i)=>i+2).find(p=>parts[0]%p===0&&Array.from({length:p-2},(_,i)=>i+2).every(k=>p%k!==0)&&(parts.length===1||p>2));
  assert(p!==undefined,'missing residue-field rank witness');
  // AB|CE flattening of the integer tensor; reduction of minors certifies its actual rank >= r.
  assert(9-nullity(X.map(v=>Number(mod(v,BigInt(p)))),9,p,0)===r,'wrong exact-rank witness');
  return actual
}
let simple=0;for(let d=2;d<=18;d++)for(let q=2;q<=19;q++)if((d-1)%q===0||(d+1)%q===0){let t=(d-1)%q===0?1:-1;for(let j=1;j<=4;j++){assert(build(d,q,[q],sites.map((_,i)=>i<j?-t:0),j)===j,"simple");simple++}}
const signed=[[4,3,5],[11,5,3],[8,7,9],[13,12,7],[34,3,35]];
let split=0;for(const [d,A,B] of signed){assert((d-1)%A===0&&(d+1)%B===0,"bad input");for(let j=1;j<=3;j++){assert(build(d,A*B,[A,B],sites.map((_,i)=>i<j?-1:i<2*j?1:0),j)===2*j,"split");split++}}
function nullity(A,n,p,d){let a=A.map((x,i)=>Number(mod(Z(x+(i%(n+1)===0?d:0)),Z(p)))),r=0;for(let c=0;c<n;c++){let j=r;while(j<n&&a[j*n+c]===0)j++;if(j===n)continue;for(let k=0;k<n;k++)[a[r*n+k],a[j*n+k]]=[a[j*n+k],a[r*n+k]];let h=1;while((h*a[r*n+c])%p!==1)h++;for(let k=r+1;k<n;k++){let u=(a[k*n+c]*h)%p;for(let b=c;b<n;b++)a[k*n+b]=((a[k*n+b]-u*a[r*n+b])%p+p)%p}r++}return n-r}
function cost(A){return A.reduce((z,v)=>z+v*v,0)}
let lower=0;for(let mask=0;mask<19683;mask++){let t=mask;const a=[];for(let i=0;i<9;i++){a.push(t%3-1);t=Math.floor(t/3)}for(const [d,p,q] of [[4,3,5],[2,5,5]]){assert(nullity(a,3,p,d)+nullity(a,3,q,d)<=cost(a),"lower");lower++}}
assert(nullity([-1],1,3,1)+nullity([-1],1,5,1)>1,"control: compatible signs must violate the proposed inequality");
let rejected=false;try{build(4,15,[15],[-1,-1,-1,0,0,0,0,0,0],3)}catch(e){rejected=e.message==="too many local terms"}assert(rejected,"control: cannot obtain two-cut CRT with one uniform sign list when d=4,Q=15")
return {simple,split,smallMatrixFieldPairs:lower,negativeControls:2}
}
console.log(regression());