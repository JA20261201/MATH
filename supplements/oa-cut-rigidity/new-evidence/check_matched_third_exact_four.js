
// Arithmetic in Z[g], coefficient lists in ascending order; no dependencies.
const norm=a=>{a=[...a];while(a.length&&a.at(-1)===0n)a.pop();return a}, plus=(a,b)=>norm(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n))), neg=a=>a.map(x=>-x), sub=(a,b)=>plus(a,neg(b)), mul=(a,b)=>{let c=[];a.forEach((x,i)=>b.forEach((y,j)=>{c[i+j]=(c[i+j]||0n)+x*y}));return norm(c)}, eq=(a,b)=>sub(a,b).length===0, product=xs=>xs.reduce(mul,[1n]),sum=xs=>xs.reduce(plus,[]);
const z=[],o=[1n],g=[0n,1n],h=mul(g,g),k=mul(g,h),p=mul(g,k),N=plus(o,k),gN=mul(g,N),u=[o,z,z],v=[z,o,z],w=[z,z,o],O=[z,z,z],A=[o,g,z],B=[o,z,neg(o)],C=[z,neg(h),o],V=[z,o,g],W=C.map((x,i)=>plus(x,V[i]));
const P=[[u,B,C],[v,B,C],[A,u,V],[A,w,V],[A,B,W],[w,v,u]],D=[[[z,z,h],[z,neg(k),z],O],[O,v,[neg(gN),z,z]],[[z,z,p],[z,h,z],[gN,z,z]],[[z,z,neg(g)],O,O],[O,O,O],[O,O,O]],L=[o,g,o,neg(o),neg(o),z],H=[neg(g),neg(h),o,k,z,gN];
function T(a,b,c,j){let i=27*a+9*b+3*c+j;return sum([c===(a+b)%3&&j===(2*a+b)%3?g:z,[1,5,43,76].includes(i)?o:z,[12,45,53,60].includes(i)?h:z])}
for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){
let idx=[a,b,c],pole=[],lin=[],other=[];for(let i=0;i<6;i++){
const x=P[i].map((r,j)=>r[idx[j]]),dx=D[i].map((r,j)=>r[idx[j]]),m=product(x),dm=sum([0,1,2].map(j=>product(x.map((e,t)=>t===j?dx[t]:e))));
pole=plus(pole,mul(L[i],m));lin=plus(lin,mul(L[i],dm));other=plus(other,mul(H[i],m));}
if(!eq(pole,z)||!eq(lin,mul(gN,T(a,b,c,1)))||!eq(other,mul(N,T(a,b,c,2)))||!eq(T(a,b,c,0),mul(g,T(a,b,c,1)))) throw Error("coefficient triple "+idx);}
const AB=[[neg(g),z,neg(g),o,z,o,z,z,z],[z,z,z,z,neg(g),z,o,z,z],[z,neg(o),z,z,z,z,z,z,g]];
const AC=[[z,neg(g),neg(k),z,o,h,z,z,z],[z,z,z,neg(o),z,z,z,g,z],[neg(g),z,z,z,z,z,z,z,o]];
const rr=Array.from({length:9},(_,i)=>i),cm=(sw,j,i)=>sw?T(i/3|0,j/3|0,i%3,j%3):T(i/3|0,i%3,j/3|0,j%3);
for(const sw of [0,1])for(const u of sw?AC:AB)for(const j of rr)if(!eq(sum(rr.map(i=>mul(u[i],cm(sw,j,i)))),z))throw Error("annihilator");
function det(M){if(!M.length)return o;return sum(M[0].map((x,j)=>mul(j%2?neg(x):x,det(M.slice(1).map(r=>r.filter((_,i)=>i!==j))))))}
const js=[1,2,4,5,7,8];for(const sw of [0,1]){let accepted=[];
for(let mask=0;mask<512;mask++){const rows=rr.filter(i=>mask>>i&1);if(rows.length!==6)continue;let dd=det(rows.map(i=>js.map(j=>cm(sw,j,i))));if(dd.filter(x=>x!==0n).length===1){accepted=rows;console.log("simple minor",sw,rows,dd.map(String));break}}
if(!accepted.length)throw Error("no nonzero monomial minor");
}
console.log("All coefficient, contraction and minor identities over Z[g] passed");


{

function run(g,q,S0){g=BigInt(g);q=BigInt(q);let N=1n+g**3n,S=S0===undefined?q*q*g*N:BigInt(S0),ZZ=[0n,0n,0n],u=[1n,0n,0n],v=[0n,1n,0n],w=[0n,0n,1n],A=[1n,g,0n],B=[1n,0n,-1n],C=[0n,-g*g,1n],V=[0n,1n,g],W=C.map((x,i)=>x+V[i]);
const P=[[u,B,C],[v,B,C],[A,u,V],[A,w,V],[A,B,W],[w,v,u]],D=[[[0n,0n,g*g],[0n,-(g**3n),0n],ZZ],[ZZ,v,[-g*N,0n,0n]],[[0n,0n,g**4n],[0n,g*g,0n],[g*N,0n,0n]],[[0n,0n,-g],ZZ,ZZ],[ZZ,ZZ,ZZ],[ZZ,ZZ,ZZ]],L=[1n,g,1n,-1n,-1n,0n],H=[-g,-g*g,1n,g**3n,0n,g*N];
const vbase=(i,j,a)=>P[i][j][a]+S*D[i][j][a];
const den=g*N*S;let X=[],lift=[],res=[],DD=[];
for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let j=0;j<3;j++){let n=27*a+9*b+3*c+j;
let num=0n;for(let i=0;i<6;i++)num+=vbase(i,0,a)*vbase(i,1,b)*vbase(i,2,c)*(j===0?g*L[i]:j===1?L[i]:H[i]*g*S);
if (num%den)throw Error("integrality");let y=num/den,t=BigInt(c===(a+b)%3&&j===(2*a+b)%3),r=BigInt([1,5,43,76].includes(n)),delta=y-g*t-r;
if(delta%(q*q))throw Error("not in grid");X.push(y);lift.push(delta/(q*q));res.push(r);const base=g*t+r+g*g*BigInt([12,45,53,60].includes(n));DD.push((y-base)/(q*q));}
let mat=Array.from({length:9},(_,i)=>[1,2,4,5,7,8].map(j=>X[9*i+j]));
const det=M=>M.length===0?1n:M[0].reduce((z,t,j)=>z+(j%2?-1n:1n)*t*det(M.slice(1).map(r=>r.filter((_,i)=>i!==j))),0n);
let d=det([0,1,2,3,4,7].map(i=>mat[i]));
console.log(["g",String(g),"q",String(q),"s",String(S),"detAB",String(d),"energy",String(res.reduce((s,t)=>s+t*t,0n)),"max|B|",String(lift.reduce((s,t)=>s>(t>0n?t:-t)?s:(t>0n?t:-t),0n)),"B nonzero",lift.filter(x=>x!==0n).length]);
return {Y:X.map(String),B:lift.map(String)};}

for(const [g,q] of [[2,2],[3,3],[4,4],[7,7]]) run(g,q);
run(2,2,6);

}

// Check the SAME explicit finite specialization s=g³N symbolically, not just examples.
const ss=mul(k,N);
function specializedEntry(a,b,c,j) {
  const idx=[a,b,c],weight=j===0?g:j===1?o:z,last=j===2?o:z;
  const rem=sum(P.map((u,i)=>{
    const x=u.map((r,k)=>r[idx[k]]),dx=D[i].map((r,k)=>r[idx[k]]);
    const p1=sum([0,1,2].map(k=>product(x.map((t,l)=>k===l?dx[l]:t))));
    const p2=sum([0,1,2].map(k=>product(x.map((t,l)=>k===l?t:dx[l]))));
    const p3=product(dx);
    return sum([product([weight,L[i],plus(p2,mul(ss,p3))]),
      product([g,last,H[i],sum([p1,mul(ss,p2),product([ss,ss,p3])])])]);
  }));
  return plus(T(a,b,c,j),mul(h,rem));
}
let actualMinor=det([0,1,2,3,4,7].map(i=>[1,2,4,5,7,8].map(j=>specializedEntry(i/3|0,i%3,j/3|0,j%3))));
if(!eq(actualMinor,p))throw Error("specialized exact-rank minor");
console.log("The actual specialized tensor has AB|CD minor g^4, polynomially verified.");
