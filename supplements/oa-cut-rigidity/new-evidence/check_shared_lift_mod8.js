// Exact standalone checker; run with Node.js. No packages.
function checker(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const code=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)code.push([a,b,(a+b)%3,(2*a+b)%3]);
 const cells=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)cells.push([a,b,c,d]);
 const cuts=[[0,1,2,3],[0,2,1,3],[0,3,1,2]];
 const edges=cuts.map(([a,b,c,d])=>cells.map(x=>[code.findIndex(t=>t[a]===x[a]&&t[b]===x[b]),code.findIndex(t=>t[c]===x[c]&&t[d]===x[d])]));
 const pc=n=>{let t=0;while(n){n&=n-1;t++}return t};
 function pass(s,e){let rr=0,cc=0;for(const k of s){rr|=1<<e[k][0];cc|=1<<e[k][1]}let a=pc(rr),b=pc(cc),o=pc(rr&cc);if(a===4&&b===4)return o<=1;if(a<3||b<3||o)return false;for(let t=0;t<4;t++){let r=0,c=0;for(let j=0;j<4;j++)if(j!==t){r|=1<<e[s[j]][0];c|=1<<e[s[j]][1]}if(pc(r)===3&&pc(c)===3)return true}return false}
 let total=0,first=0,second=0;const all=[];for(let a=0;a<78;a++)for(let b=a+1;b<79;b++)for(let c=b+1;c<80;c++)for(let d=c+1;d<81;d++){total++;let s=[a,b,c,d];if(!pass(s,edges[0]))continue;first++;if(!pass(s,edges[1]))continue;second++;if(pass(s,edges[2]))all.push(s)}
 const perms=a=>a.length===0?[[]]:a.flatMap((v,i)=>perms(a.filter((x,j)=>i!==j)).map(p=>[v,...p])); const idx=x=>x.reduce((a,b)=>3*a+b,0);const cs=new Set(code.map(idx));const maps=[];
 for(const p of perms([0,1,2,3]))for(let m=0;m<16;m++){let signs=p.map((_,j)=>m>>j&1?2:1);let f=x=>p.map((k,j)=>signs[j]*x[k]%3);if(!code.every(x=>cs.has(idx(f(x)))))continue;for(const t of code)maps.push(cells.map(x=>idx(f(x).map((n,j)=>(n+t[j])%3))))}
 assert(new Set(maps.map(m=>m.join(","))).size===432,"symmetry group");
 const key=s=>s.slice().sort((a,b)=>a-b).join(",");const unseen=new Set(all.map(key));const orbits=[];
 while(unseen.size){const s=unseen.values().next().value.split(",").map(Number);const orb=new Set(maps.map(m=>key(s.map(k=>m[k]))));for(const k of orb){assert(unseen.has(k),"orbit partition");unseen.delete(k)}orbits.push({s,size:orb.size})}
 // For each binary w, A(w+2t)=0 mod4 iff A w is even and A t mod2 equals −Aw/2 mod2.
 const bits=Array.from({length:512},(_,m)=>Array.from({length:9},(_,k)=>(m>>k)&1));
 const lift=(A)=>{
  const mul=w=>A.map(row=>row.reduce((a,b,j)=>a+b*w[j],0));
  const pack=v=>v.reduce((a,b,j)=>a|((b&1)<<j),0);
  const images=new Map();for(const w of bits){const k=pack(mul(w));if(!images.has(k))images.set(k,w)}
  const basis=new Map(),out=[];
  for(let i=1;i<512;i++){const w=bits[i],v=mul(w);if(v.some(t=>t&1))continue;const t=images.get(pack(v.map(n=>n/2)));if(!t)continue;let x=i;for(let j=8;j>=0;j--)if(x>>j&1){if(basis.has(j))x^=basis.get(j);else{basis.set(j,x);out.push(w.map((v,k)=>v+2*t[k]));break}}}
  return out
 };
 const transpose=A=>A[0].map((_,j)=>A.map(row=>row[j]));
 const equation=(A,u,v,e)=>{let mask=0n,ab=0;for(let k=0;k<81;k++){const [r,c]=e[k];if((u[r]*v[c])&1)mask|=1n<<BigInt(k)}for(let i=0;i<9;i++)for(let j=0;j<9;j++)ab+=u[i]*A[i][j]*v[j];assert(ab%4===0,"lift residual");return [mask,((ab/4)&1)]};
 const add=(basis,mask,rhs)=>{while(mask){const j=mask.toString(2).length-1;if(basis.has(j)){const [x,y]=basis.get(j);mask^=x;rhs^=y}else{basis.set(j,[mask,rhs]);return true}}return rhs===0};
 function compatible(s,sg){
  let basis=new Map(),slack=null, dims=[];
  for(const e of edges){
   const A=Array.from({length:9},(_,i)=>Array.from({length:9},(_,j)=>i===j?2:0));
   for(let k=0;k<4;k++){const [r,c]=e[s[k]];A[r][c]+=(sg>>k&1)?-1:1}
   const u=lift(transpose(A)),v=lift(A);assert(u.length===v.length,"left/right dimension");dims.push(u.length);
   if(u.length<3)return false;assert(u.length===3||u.length===4,"unexpected slack");
   const eq=u.flatMap(x=>v.map(y=>equation(A,x,y,e)));
   if(u.length===4){assert(!slack,"multiple slack cuts");slack=eq}
   else for(const [m,r] of eq)if(!add(basis,m,r))return false;
  }
  if(!slack)return true;
  for(let u=0;u<16;u++)for(let v=0;v<16;v++){if((u===0)!==(v===0))continue;let b=new Map(basis),ok=true;for(let j=0;j<16&&ok;j++){let [m,r]=slack[j];ok=add(b,m,r^((u>>(j>>2)&1)*(v>>(j%4)&1)))}if(ok)return true}
  return false
 }
 let kept=0,keptSigns=0,keptSupports=0,keptSigned=0;const detail=[];
 for(const {s,size} of orbits){let count=0;for(let g=0;g<16;g++)if(compatible(s,g))count++;if(count){kept++;keptSigns+=count;keptSupports+=size;keptSigned+=size*count;}detail.push({s,size,count})}
 const out={total,first,second,individualSupports:all.length,orbits:orbits.length,signRepresentatives:orbits.length*16,keptOrbits:kept,keptSigns,keptSupports,keptSigned};
 assert(total===1663740&&all.length===13320&&orbits.length===42&&kept===18&&keptSigns===288&&keptSupports===4896&&keptSigned===78336,"count mismatch");
 // Independent negative control stated in text, exact lifted kernel certificate is not the same algorithm as the gate.
 const s=[[0,0,0,1],[0,0,0,2],[0,1,2,1],[1,1,0,2]].map(idx);
 assert(edges.every(e=>pass(s,e)),"negative control single-cut pass");assert(!compatible(s,0),"negative control shared lift rejected");
 return {out,detail}
}
console.log(JSON.stringify(checker().out,null,2));

function verifyExamples(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const code=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)code.push([a,b,(a+b)%3,(2*a+b)%3]);
 const cells=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)cells.push([a,b,c,d]);
 const idx=x=>x.reduce((a,b)=>3*a+b,0), cuts=[[0,1,2,3],[0,2,1,3],[0,3,1,2]];
 const edges=cuts.map(([a,b,c,d])=>cells.map(x=>[code.findIndex(t=>t[a]===x[a]&&t[b]===x[b]),code.findIndex(t=>t[c]===x[c]&&t[d]===x[d])]));
 const s=[[0,0,0,1],[0,0,0,2],[0,1,2,1],[1,1,0,2]].map(idx);
 const cert=[
 [2,"022210010","000100020","800000040000000",1],
 [2,"000200010","000100020","800000000000000",1],
 [1,"200100100","100200000","1000000040000000",1],
 [0,"020000100","100010020","1040000000000000",0],
 [0,"020000100","100002000","40000000000000",0]
 ];
 // Independent five-equation contradiction, with codeword-indexed rows and columns.
 let xor=0n,bit=0;
 for(const [cut,us,vs,want,rhs] of cert){const e=edges[cut],u=[...us].map(Number),v=[...vs].map(Number);const A=Array.from({length:9},(_,i)=>Array.from({length:9},(_,j)=>i===j?2:0));for(const k of s){let [r,c]=e[k];A[r][c]++}
  for(let i=0;i<9;i++){assert(A[i].reduce((t,x,j)=>t+x*v[j],0)%4===0,"right kernel");assert(A.reduce((t,row,j)=>t+u[j]*row[i],0)%4===0,"left kernel")}
  let mask=0n,ab=0;for(let k=0;k<81;k++){let [r,c]=e[k];if(u[r]*v[c]&1)mask|=1n<<BigInt(k)}for(let i=0;i<9;i++)for(let j=0;j<9;j++)ab+=u[i]*A[i][j]*v[j];assert(mask===BigInt("0x"+want)&&((ab/4)&1)===rhs,"mask or rhs");xor^=mask;bit^=rhs;
 }
 assert(xor===0n&&bit===1,"contradiction");
 for(const d of [2,3,4,5,6,17]){
  const T=Array(81).fill(0),R=Array(81).fill(0),B=Array(81).fill(0);
  for(const x of code)T[idx(x)]=1;
  for(let t=0;t<3;t++){R[idx([1,t,t,t])]=1;B[idx([0,t,(t+1)%3,(t+2)%3])]=1}
  R[idx([2,0,0,0])]=1;
  const M=T.map((x,i)=>d*x+R[i]+d*d*B[i]);
  assert(R.reduce((s,r)=>s+r*r,0)===4,"energy");
  for(let i=0;i<27;i++)assert(M[i]===d*M[i+27],"dependent leading slices");
 }
 return "certificate and explicit cut-only barrier passed"
}
console.log(verifyExamples());

function verifyPairSpaces(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const x=a%b;a=b;b=x}return a};
 const norm=r=>{let g=0n;for(const a of r)g=gcd(g,a);return g?r.map(x=>x/g):r};
 const elimination=M=>{let A=M.map(r=>r.map(BigInt)),rank=0,piv=[];for(let j=0;j<A[0].length&&rank<A.length;j++){let k=A.findIndex((r,i)=>i>=rank&&r[j]!==0n);if(k<0)continue;[A[rank],A[k]]=[A[k],A[rank]];A[rank]=norm(A[rank]);for(let i=0;i<A.length;i++)if(i!==rank&&A[i][j]){let p=A[rank][j],q=A[i][j];A[i]=norm(A[i].map((v,k)=>p*v-q*A[rank][k]))}piv.push(j);rank++}return {A,piv,rank}};
 const ker=M=>{const {A,piv,rank}=elimination(M);const n=M[0].length;let free=Array.from({length:n},(_,i)=>i).filter(i=>!piv.includes(i));const den=piv.reduce((v,j,i)=>v*A[i][j],1n);const basis=free.map(k=>{let v=Array(n).fill(0n);v[k]=den;for(let i=0;i<rank;i++)v[piv[i]]=-A[i][k]*(den/A[i][piv[i]]);return norm(v)});for(const v of basis)assert(M.every(r=>r.reduce((s,x,i)=>s+BigInt(x)*v[i],0n)===0n),"kernel vector");return {basis,rank}};
 const cells=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)cells.push([a,b,c,d]);const idx=x=>x.reduce((a,b)=>3*a+b,0);
 const tri=cells.slice(0,27).map(x=>x.slice(1));
 const T=Array(81).fill(0);for(let a=0;a<3;a++)for(let b=0;b<3;b++)T[idx([a,b,(a+b)%3,(2*a+b)%3])]=1;
 const H=T.map(x=>2*x);for(let t=0;t<3;t++){H[idx([1,t,t,t])]++;H[idx([0,t,(t+1)%3,(t+2)%3])]+=4}
 function dim(h){let L=[];for(let t=1;t<=3;t++){let [j,k]=[1,2,3].filter(x=>x!==t);let M=Array.from({length:9},()=>Array(9).fill(0));for(let i=0;i<81;i++){let x=cells[i];M[3*x[0]+x[t]][3*x[j]+x[k]]=h[i]}let {basis,rank}=ker(M);assert(rank===6,"cut rank");for(const n of basis)for(let s=0;s<3;s++)L.push(tri.map(x=>x[t-1]===s?n[3*x[j-1]+x[k-1]]:0n))}
 return 27-elimination(L).rank;
 }
 const counts={};for(let k=54;k<81;k++)for(const sign of [-1,1]){let h=H.slice();h[k]+=sign;let d=dim(h);counts[d]=(counts[d]??0)+1}
 let pos=H.slice();pos[idx([0,0,0,0])]+=14;pos[idx([1,0,0,0])]+=7;
 const posDim=dim(pos),negDim=dim(H);
 assert(counts[2]===12&&counts[4]===42&&posDim===10&&negDim===4,"pair dimension check");
 return {counts,positive:posDim,negative:negDim}
}
console.log(JSON.stringify(verifyPairSpaces()));
