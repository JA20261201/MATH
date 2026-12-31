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

function replay(){
const ok=(x,m)=>{if(!x)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i), zeros=(m,n)=>seq(m).map(()=>Array(n).fill(0)), id=n=>seq(n).map(i=>seq(n).map(j=>+(i===j)));
const T=Array(81).fill(0);for(const a of seq(3))for(const b of seq(3))T[27*a+9*b+3*((a+b)%3)+(2*a+b)%3]=2;
function H(X,l){let M=zeros(54,81),tr=seq(4).filter(i=>i!==l);for(const i of seq(27)){const t=[i/9|0,(i/3|0)%3,i%3];for(const k of seq(3))for(const a of seq(3))for(const b of seq(3)){let z=[];z[l]=a;tr.forEach((s,j)=>z[s]=j===k?b:t[j]);let x=X[z.reduce((a,b)=>a*3+b,0)],c=27*k+9*t[k]+3*a+b;if(!k){M[i][c]+=x;M[i+27][c]+=x}else M[i+27*(k-1)][c]-=x}}return M}
function red(M){const A=M.map(r=>r.map(x=>x&7)),U=id(54),V=id(81);let h=0;for(const bit of [1,2])while(h<54){let p,q;outer:for(p=h;p<54;p++)for(q=h;q<81;q++)if(A[p][q]&bit)break outer;if(p===54)break;
for(const B of [A,U])[B[p],B[h]]=[B[h],B[p]];for(const B of [A,V])for(const r of B)[r[q],r[h]]=[r[h],r[q]];
for(let i=h+1;i<54;i++){let k=bit===1?A[i][h]*A[h][h]:(A[i][h]>>1)&1;if(k)for(const B of [A,U])for(let j=0;j<B[i].length;j++)B[i][j]=(B[i][j]-k*B[h][j])&7}
for(let j=h+1;j<81;j++){let k=bit===1?A[h][j]*A[h][h]:(A[h][j]>>1)&1;if(k)for(const B of [A,V])for(let i=0;i<B.length;i++)B[i][j]=(B[i][j]-k*B[i][h])&7}h++}return {h,A,U,V}}
const units=seq(4).map(l=>seq(81).map(k=>{let x=Array(81).fill(0);x[k]=1;return H(x,l).flatMap((row,i)=>row.flatMap((v,j)=>v?[[i,j]]:[]))}));
const cases=[
[[0,14,47,62],3,50],[[1,2,43,76],3,50],[[1,5,15,64],0,49],[[1,14,47,62],3,50],[[1,15,57,64],0,49],
[[1,2,16,73],0,48,[{1:2,2:2,3:1,4:2}],[{8:2,10:2,27:2,31:1,47:2,64:2}]],
[[1,5,17,37],1,48,[{16:2,26:3,29:2,53:1}],[{11:3,48:2,66:1}]],
[[1,5,43,74],3,48,[{6:2,19:2,26:1,33:2}],[{8:2,48:2,62:1}]],
[[1,14,35,74],1,48,[{38:2,39:1,42:2}],[{17:2,29:2,79:1}]],
[[1,25,31,64],3,48,[{0:2,10:2,27:2,42:1}],[{13:2,27:1,30:2,67:2}]],
[[1,14,43,76],3,46,[{6:2,26:1,49:2},{7:2,23:2,24:1,34:2},{5:2,16:2,32:2,38:1}],[{24:2,41:2,69:1},{5:2,52:2,71:1},{4:2,44:1,79:2}]],[[1,2,16,35],2,47]];
const minor=[[0,1,0,6],[0,1,0,28],[0,1,7,18],[0,2,0,3],[0,2,0,13],[0,2,0,14],[0,2,0,17],[0,2,0,18],[0,2,0,22],[0,2,3,13],[0,2,3,18],[0,4,0,31],[0,4,18,31],[0,6,0,22],[1,2,0,6],[1,2,3,6],[1,2,3,7],[1,4,0,7],[2,3,0,7],[2,4,18,31]];
const {detail,out}=checker(),live=new Map(detail.filter(e=>e.count).map(e=>[e.s.join(),e]));let evaluations=0;
for(const [s,l,h,us,vs] of cases){ok(live.get(s.join())?.count===16,'coverage');live.delete(s.join());for(const sign of seq(16)){let x=T.slice();s.forEach((j,i)=>x[j]+=sign&(1<<i)?-1:1);const M=H(x,l),r=red(M);ok(r.h===h,'h');if(h>48)continue;
if(us){for(const [i,u] of us.entries()){for(const j of seq(81))ok(!(Object.entries(u).reduce((a,[k,v])=>a+v*M[k][j],0)&3),'left');for(const [j,v] of vs.entries()){let z=0;for(const k of seq(54)){let a=Object.entries(v).reduce((s,[n,w])=>s+M[k][n]*w,0);ok(!(a&3),'right');z+=a*(u[k]||0)}ok((z&7)===4*+(i===j),'constant');for(const e of units[l])ok(!(e.reduce((s,[a,b])=>s^((u[a]||0)&(v[b]||0)),0)&1),'linear')}}ok(h+us.length>48,'compression');continue}
const {A,U,V}=r;const forms=new Map;function form(i,j){let key=i*34+j;if(!forms.has(key)){let a=i+h,b=j+h;ok(!(A[a][b]&3),'residual');forms.set(key,[A[a][b]>>2,...units[l].map(e=>e.reduce((s,[x,y])=>s^(U[a][x]&V[y][b]&1),0))])}return forms.get(key)}
const tests=minor.map(([i,j,a,b])=>[form(i,a),form(j,b),form(i,b),form(j,a)]);for(let p=0;p<=81;p++)for(let q=0;q<Math.max(p,1);q++){const bit=f=>f[0]^(p?f[p]:0)^(q?f[q]:0);ok(tests.reduce((s,[a,b,c,d])=>s^(bit(a)&bit(b))^(bit(c)&bit(d)),0)===1,'quadratic');evaluations++}
}}
const survivors=[...live.values()].map(e=>e.s.join()),raw=[...live.values()].reduce((s,e)=>s+e.size,0);ok(raw===2376&&survivors.length===6&&evaluations===53152,'counts');return {initial:out.orbits,afterCuts:out.keptOrbits,afterDirectAndSaturated:out.keptOrbits-10,survivors,raw,signedRepresentatives:16*live.size,evaluations}}

console.log(JSON.stringify(replay(),null,2));

// Exact sign-equivalence at d=Q=2: local diagonal signs fix 2T modulo 4.
function signOrbit(s){const masks=[];for(let a=0;a<4;a++)for(let t=0;t<3;t++){let mask=0;for(let i=0;i<4;i++)if(Math.floor(s[i]/(3**(3-a)))%3===t)mask|=1<<i;masks.push(mask)}const span=new Set([0]);for(const m of masks)for(const n of [...span])span.add(m^n);if(span.size!==16)throw Error("sign transfer");return masks}
const allPositiveSupports=[[1,5,20,76],[1,5,43,76],[1,5,71,76],[1,5,38,76],[1,5,69,76],[1,4,59,73]];
console.log(JSON.stringify({exactSignMasks:allPositiveSupports.map(signOrbit)}));
