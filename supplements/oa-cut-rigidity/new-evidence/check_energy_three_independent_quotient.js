// Node.js; no dependencies, no subprocesses. All 168 supports and all 8 signs are checked directly.
// Coordinates are (a,b,a+b,2a+b). Each projection cokernel is represented as missing colors modulo diagonal.

const words=Array.from({length:81},(_,n)=>[Math.floor(n/27),Math.floor(n/9)%3,Math.floor(n/3)%3,n%3]);
const sites=words.map((w,i)=>w[2]===(w[0]+w[1])%3&&w[3]===(2*w[0]+w[1])%3?i:-1).filter(i=>i>=0);
const subsets=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
const comp=P=>[0,1,2,3].filter(i=>!P.includes(i));
const key=(w,P)=>P.reduce((x,i)=>3*x+w[i],0);
const pulls=subsets.slice(0,3).map(P=>{const C=comp(P);return Object.fromEntries(sites.map(i=>[key(words[i],C),key(words[i],P)]))});
const allowed=(ss)=>subsets.slice(0,3).every((P,h)=>new Set(ss.flatMap(i=>[key(words[i],P),pulls[h][key(words[i],comp(P))]])).size===6);
const ker=(S,sg,D)=>{
  const colors=subsets.filter(P=>P.every(i=>D.includes(i)));
  const m=colors.length;
  const n=3**D.length;
  const avail=Array.from({length:n},()=>new Map());
  const cols=[];
  for(let j=0;j<m;j++){const P=colors[j],C=comp(P),rem=D.filter(i=>!P.includes(i));
   const ts=Object.fromEntries(sites.map(i=>[key(words[i],C),words[i]]));
   const rs=Object.fromEntries(S.map((v,k)=>[key(words[v],C),[words[v],sg[k]]]));
   for(let suff=0;suff<3**rem.length;suff++) for(let cc=0;cc<9;cc++){
    const out=(v)=>{const t=v.slice();for(let k=0;k<rem.length;k++) t[rem[k]]=Math.floor(suff/3**(rem.length-k-1))%3;return key(t,D)};
    const rw=rs[cc]?out(rs[cc][0]):-1, tw=out(ts[cc]);
    const c={j,rw,tw,sgn:rs[cc]?.[1],i:cols.length};cols.push(c);
    if(rw>=0){if(avail[rw].has(j)) throw Error('noninjective');avail[rw].set(j,c);}
   }
  }
  let r=0,z=0;const labs=[];
  for(const A of avail){r+=Math.min(A.size,m-1);const missing=colors.map((_,i)=>i).filter(j=>!A.has(j));labs.push([missing,z]);z+=Math.max(0,missing.length-1)}
  let kg=0;const pre=[];
  function add(map,k,v){let nv=(map.get(k)||0)+v;if(nv)map.set(k,nv);else map.delete(k);}
  function contribute(col,v,map){const [ms,off]=labs[col.tw],pos=ms.indexOf(col.j);if(pos<0)return;if(pos>0)add(map,off+pos-1,v);else for(let k=1;k<ms.length;k++)add(map,off+k-1,-v);}
  for(const c of cols)if(c.rw<0){const map=new Map();contribute(c,1,map);pre.push(map);kg++;}
  for(const A of avail)if(A.size===m){const map=new Map();for(const c of A.values())contribute(c,c.sgn,map);pre.push(map);kg++;}
  if(kg!==cols.length-r||z!==n*(m-1)-r)throw Error('rank');
  const piv=[];let rem=0,max=0;
  for(const col of pre){for(const [row,v] of piv){const f=col.get(row);if(!f)continue;for(const [k,x] of v)add(col,k,-f*x);}
   for(const v of col.values())max=Math.max(max,Math.abs(v));
   const ent=[...col].find(([k,x])=>Math.abs(x)===1);if(!ent){if(col.size)rem++;continue;}
   const [row,x]=ent;if(x===-1)for(const [k,y] of col)col.set(k,-y);piv.push([row,col]);}
  return [r,piv.length,rem,max];
};

const witnesses = [[0,1,2],[0,1,3],[0,2,3],[1,2,3],[0,1,2,3]];
const reps = [[1,43,76],[1,17,59],[1,43,77]];
const expected=[[24,26],[159,161],[24,28]];
const signs = Array.from({length:8},(_,s)=>[0,1,2].map(j=>((s>>j)&1)?-1:1));
let supports=0,verified=0;
const classes={};
for(let a=0;a<81;a++)for(let b=a+1;b<81;b++)for(let c=b+1;c<81;c++){
 const ss=[a,b,c];if(!allowed(ss))continue;supports++;
 // Use a suitable witness for this actual support, without assuming orbit invariance.
 let possible=[...witnesses];
 for(const sg of signs){
  const pos=possible.findIndex(D=>{
   const [r,s,remaining,maxabs]=ker(ss,sg,D);const cap=D.length===3?48:318;
   if(r+s<=cap) return false;
   if(remaining!==0||maxabs!==1) throw Error("unexpected residual or intermediate");
   const k=[D.length,r,s].join(","); classes[k]=(classes[k]||0)+1;
   return true;
  });
  if(pos<0) throw Error("No certificate for "+JSON.stringify([ss,sg]));
  [possible[0],possible[pos]]=[possible[pos],possible[0]];
  verified++;
 }
}
if(supports!==168||verified!==1344)throw Error("count mismatch");
for(let i=0;i<3;i++)for(const sg of signs){const r=ker(reps[i],sg,witnesses[i===1?4:0]);if(!expected[i].every((v,k)=>r[k]===v))throw Error("reference mismatch");}
console.log(JSON.stringify({supports,verified,classes}));
