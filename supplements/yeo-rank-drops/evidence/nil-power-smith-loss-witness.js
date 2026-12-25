// Exact integer/rational witness for positive nil Smith loss.
// A acts on primitive nil basis u,v; index charge enlarges q32 class.
const A=[[1n,-1n,0n,4n],[-1n,1n,1n,-4n],[0n,0n,1n,-8n],[0n,0n,-8n,64n]];
const u=[1n,1n,0n,0n],v=[0n,0n,8n,1n],w=[1n,-1n,0n,0n],z=[0n,0n,1n,-8n];
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
const mul=(A,x)=>A.map(r=>dot(r,x));
const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
const scale=(a,s)=>a.map(x=>x*s);
const trans=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const ck=(p,m)=>{if(!p)throw Error(m)};
ck(eq(mul(A,u),scale(u,0n)),"Au=0");
ck(eq(mul(A,v),scale(u,4n)),"Av=4u");
ck(dot(w,u)===0n&&dot(w,v)===0n&&dot(z,u)===0n&&dot(z,v)===0n,"orthogonal complement");
ck(dot(w,mul(A,w))===2n*dot(w,w),"positive quotient eigenvalue 2");
ck(dot(z,mul(A,z))===65n*dot(z,z),"positive quotient eigenvalue 65");
ck(dot(z,mul(A,w))===0n,"triangular quotient");
ck(u[0]===1n&&v[3]===1n,"primitive disjoint basis");
const AT=trans(A),Au=mul(AT,u),Av=mul(AT,v);
ck(eq(Au,[0n,0n,1n,0n]),"Aᵀu");
ck(eq(Av,[0n,0n,0n,0n]),"Aᵀv");
const p=dot(Au,Au),q=dot(u,u);
ck(p===1n&&q===2n,"E0=1/2");
const J=1n,e=2n; // N=[[0,4],[0,0]], sole positive Smith factor 4.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a}
const N=[[0n,4n],[0n,0n]],rankOneMinor=N.flat().reduce(gcd,0n);
ck(rankOneMinor===4n&&N[0][0]*N[1][1]-N[0][1]*N[1][0]===0n,"nil Smith 4");
const C0=[[4n,4n],[0n,4n]],c0minor=C0.flat().reduce(gcd,0n),det=C0[0][0]*C0[1][1]-C0[0][1]*C0[1][0];
ck(c0minor===4n&&det/c0minor===4n,"coker C0 = Z/4⊕Z/4");
ck(J*q>p,"old nil energy class fails");
ck(2n*(J*q-p)<=e*q,"new charged class passes");
console.log(JSON.stringify({status:"PASS",J:String(J),E0:String(p)+"/"+String(q),nilSmith:String(rankOneMinor),C0Smith:[String(c0minor),String(det/c0minor)],ell1:String(e),oldClass:false,newClass:true}));

// Exact zero-loss limitation with a positive nil-energy deficit.
const A0=[[1n,-1n,0n,1n],[-1n,1n,1n,-1n],[0n,0n,1n,-2n],[0n,0n,-2n,4n]];
const v0=[0n,0n,2n,1n],z0=[0n,0n,1n,-2n];
ck(eq(mul(A0,u),scale(u,0n))&&eq(mul(A0,v0),u),"zero-charge nil action");
ck(v0[3]===1n&&u[0]===1n,"primitive limitation basis");
ck(dot(w,mul(A0,w))===2n*dot(w,w),"limitation quotient eig2");
ck(dot(z0,mul(A0,z0))===5n*dot(z0,z0)&&dot(z0,mul(A0,w))===0n,"limitation quotient eig5");
const A0T=trans(A0);
ck(eq(mul(A0T,u),[0n,0n,1n,0n])&&eq(mul(A0T,v0),[0n,0n,0n,0n]),"limitation row energy 1/2");
ck(A0.flat().reduce((s,x)=>s+x*x,0n)===32n,"limitation E=32");
const N0=[[0n,1n],[0n,0n]],N0minor=N0.flat().reduce(gcd,0n);
ck(N0minor===1n&&N0[0][0]*N0[1][1]-N0[0][1]*N0[1][0]===0n,"limitation nil Smith1, loss0");
console.log(JSON.stringify({status:"PASS",limitation:true,J:"1",E0:"1/2",E:"32",nilSmith:String(N0minor),ell1:"0",chargedClass:false}));
