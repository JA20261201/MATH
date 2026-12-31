// audit-arc.js: no dependencies; polynomials in d,s over Z; key = deg_d + 1000*deg_s.
const mono=(v,k=0)=>v?new Map([[k,BigInt(v)]]):new Map();
const add=(...xs)=>{const r=new Map;for(const x of xs)for(const [k,v] of x){let n=(r.get(k)||0n)+v;if(n)r.set(k,n);else r.delete(k)}return r};
const neg=x=>new Map([...x].map(([k,v])=>[k,-v]));
const times=(x,y)=>{const r=new Map;for(const [k,v] of x)for(const [l,w] of y){const n=(r.get(k+l)||0n)+v*w;if(n)r.set(k+l,n);else r.delete(k+l)}return r};
const z=mono(0),I=mono(1),p=(...xs)=>xs.reduce(times,I),g=mono(1,1),s=mono(1,1000),D=add(p(g,g),neg(g),I),N=add(I,p(g,g,g));
const eq=(a,b,why)=>{if(add(a,neg(b)).size)throw Error(why)};
const polydiv=(A,B)=>{let a=new Map(A),q=z,bmax=Math.max(...B.keys());if(B.get(bmax)!==1n)throw Error("not monic");while(a.size){const amax=Math.max(...a.keys());const k=amax-bmax;if(k<0||amax%1000<bmax%1000||((amax/1000)|0)<((bmax/1000)|0))throw Error('inexact division');const t=mono(a.get(amax),k);q=add(q,t);a=add(a,neg(times(t,B)))}return q};
const u=[I,z,z],v=[z,I,z],w=[z,z,I],Z=[z,z,z],A=[I,g,z],J=[I,z,neg(I)],C=[z,neg(p(g,g)),I],V=[z,I,g],W=C.map((t,k)=>add(t,V[k]));
const six=[[u,J,C,[z,z,p(g,g)],[z,neg(p(g,g,g)),z],Z,I,neg(g)],
[v,J,C,Z,v,[neg(p(g,N)),z,z],g,neg(p(g,g))],
[A,u,V,[z,z,p(g,g,g,g)],[z,p(g,g),z],[p(g,N),z,z],I,I],
[A,w,V,[z,z,neg(g)],Z,Z,neg(I),p(g,g,g)],
[A,J,W,Z,Z,Z,neg(I),z],[w,v,u,Z,Z,Z,z,p(g,N)]];
const B=[12,45,53,60],R=[1,5,43,76],den=p(g,N,s);
const X=[],P=[];
for(let i=0;i<81;i++){let a=i/27|0,b=(i/9|0)%3,c=(i/3|0)%3,e=i%3;
let num=add(...six.map(row=>{const [x,y,z0,dx,dy,dz,lambda,beta]=row;return p(add(x[a],p(s,dx[a])),add(y[b],p(s,dy[b])),add(z0[c],p(s,dz[c])),[p(g,lambda),lambda,p(g,s,beta)][e])}));
let Y=add((a+b)%3===c&&(2*a+b)%3===e?g:z,R.includes(i)?I:z,B.includes(i)?p(g,g):z);
// D*(num-den*Y)/(s*d*den) should be an integer polynomial P_i.
P.push(polydiv(p(D,add(num,neg(p(den,Y)))),p(s,g,den)));
X.push(num)}
for(const i of [...B,...R,0,13,26,32,42,46,61,75])eq(P[i],z,'protected '+i);
eq(P[2],D,'pivot one');eq(P[44],p(g,add(g,neg(I))),'pivot two');
function det(m){if(!m.length)return I;return add(...m[0].map((a,k)=>a.size?p(k%2?neg(a):a,det(m.slice(1).map(r=>r.filter((_,j)=>j!==k)))):z))}
for(const [cols,power] of [[[1,2,4,5,7,8],4],[[0,3,8,5,6,2],7]]){
const mat=[0,1,2,3,4,7].map(i=>cols.map(j=>X[9*i+j]));eq(det(mat),p(mono(1,power),...Array(6).fill(den)),'all-s minor '+power)}
console.log(JSON.stringify({entries:P.length,nonzero_P:P.filter(t=>t.size).length,protected_B:B,protected_R:R,protected_T:[0,13,26,32,42,46,61,75],pivots:[2,44],minors:[4,7]}));