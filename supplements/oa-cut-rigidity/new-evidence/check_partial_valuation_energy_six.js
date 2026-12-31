const search = () => {const coords=Array.from({length:81},(_,i)=>[Math.floor(i/27),Math.floor(i/9)%3,Math.floor(i/3)%3,i%3]);const cuts=[[0,1,2,3],[0,2,1,3],[0,3,1,2]],key=(x,i,j)=>3*x[i]+x[j],T=coords.filter(([a,b,c,e])=>c===(a+b)%3&&e===(2*a+b)%3);const perms=cuts.map(([a,b,c,e])=>new Map(T.map(x=>[key(x,c,e),key(x,a,b)])));const cand=coords.map((x,id)=>({x,id,arcs:cuts.map(([a,b,c,e],i)=>[key(x,a,b),perms[i].get(key(x,c,e))])})).filter(({arcs})=>arcs.every(([u,v])=>u!==v));function ok(s,f){const arcs=s.map(z=>z.arcs[f]);let start=arcs.map(a=>a[0]),end=arcs.map(a=>a[1]);let M=start.filter(v=>end.includes(v));return M.length===3&&arcs.every(([u,v])=>M.includes(u)!==M.includes(v))}let ct=[0,0,0,0],wits=[];function visit(s,idx){if(s.length===6){ct[0]++;for(let k=0;k<3;k++){if(!ok(s,k))return;ct[k+1]++}wits.push(s.map(z=>z.id));return}for(let k=idx;k<=cand.length-6+s.length;k++){let z=cand[k];if(!s.every(w=>z.x.filter((v,i)=>v===w.x[i]).length<=1))continue;s.push(z);visit(s,k+1);s.pop()}}visit([],0);return {ct,wits}};
const filter = () => {const coords=Array.from({length:81},(_,i)=>[Math.floor(i/27),Math.floor(i/9)%3,Math.floor(i/3)%3,i%3]);const cuts=[[0,1,2,3],[0,2,1,3],[0,3,1,2]],key=(x,i,j)=>3*x[i]+x[j],T=coords.filter(([a,b,c,e])=>c===(a+b)%3&&e===(2*a+b)%3);const perms=cuts.map(([a,b,c,e])=>new Map(T.map(x=>[key(x,c,e),key(x,a,b)])));const cand=coords.map((x,id)=>({x,id,arcs:cuts.map(([a,b,c,e],i)=>[key(x,a,b),perms[i].get(key(x,c,e))])})).filter(({arcs})=>arcs.every(([u,v])=>u!==v));const cells=coords.map((x,id)=>cuts.map(([a,b,c,e],i)=>[key(x,a,b),perms[i].get(key(x,c,e))]));function forced(ids){const map=new Map();const answers=[];for(let i=0;i<3;i++){const arcs=ids.map(id=>cells[id][i]);let u=arcs.map(a=>a[0]),v=arcs.map(a=>a[1]),S=u.filter(k=>!v.includes(k)),T=v.filter(k=>!u.includes(k)),f=new Map(arcs);let one=[],zero=[];for(let idx=0;idx<81;idx++){const [x,y]=cells[idx][i];if(!T.includes(x)||!S.includes(y))continue;const val=f.get(f.get(y))===x?1:0;(val?one:zero).push(idx);if(map.has(idx)&&map.get(idx)!==val)return false;map.set(idx,val)}answers.push({one,zero})}return answers}return ids=>ids.map(z=>[z,forced(z)]).filter(x=>x[1]);};
const p=search(), hits=filter()(p.wits);
console.log(p.ct,hits.length); // [7128,432,120,96] 24
const fam=new Set();for(let axis=0;axis<4;axis++)for(let h of [1,2])for(let skip=0;skip<3;skip++){let ids=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++){let x=[a,b,(a+b)%3,(2*a+b)%3];if(x[axis]!==skip){x[axis]=(x[axis]+h)%3;ids.push(x.reduce((z,w)=>3*z+w,0))}}fam.add(ids.sort((a,b)=>a-b).join())};if(fam.size!==24||hits.length!==24||!hits.every(([z])=>fam.has(z.join())))throw Error('orbit');

// Exact structural pencil certificate, all 24 surviving supports and 64 sign patterns.
// The 54x81 linear pencil uses the three two-coordinate cuts in the unshifted domain.
const assert=(v,msg)=>{if(!v)throw Error(msg)};
const words=Array.from({length:81},(_,i)=>[Math.floor(i/27),Math.floor(i/9)%3,Math.floor(i/3)%3,i%3]);
const enc=x=>x.reduce((a,b)=>3*a+b,0);
const base=words.filter(([a,b,c,e])=>c===(a+b)%3&&e===(2*a+b)%3);
const pairs=[[0,1],[0,2],[1,2]];
const triple=Array.from({length:27},(_,i)=>[Math.floor(i/9),Math.floor(i/3)%3,i%3]);
const unit=(p)=>p===0?[-1,-1]:p===1?[1,0]:[0,1];
// Each R column is supported at exactly one word when nonzero because complementary pairs are injective.
function pencil(D,V){
  let cols=Array.from({length:81},()=>Array(54).fill(0));
  for(let i=0;i<3;i++){
    let P=pairs[i].map(k=>D[k]), S=D.find(k=>!P.includes(k)), C=[0,1,2,3].filter(k=>!P.includes(k));
    for(let x=0;x<81;x++)if(V[x]){
      const a=words[x],c0=3*a[C[0]]+a[C[1]];
      for(let suffix=0;suffix<3;suffix++){
        let w=D.map(k=>k===S?suffix:a[k]), row=enc(w), col=27*i+9*suffix+c0;
        for(let j=0;j<2;j++)cols[col][27*j+row]+=unit(i)[j]*V[x];
      }
    }
  }
  return cols
}
let certified=0;for(let axis=0;axis<4;axis++)for(let shift of [1,2])for(let skip=0;skip<3;skip++){
 const S=base.filter(x=>x[axis]!==skip).map(x=>{let y=x.slice();y[axis]=(y[axis]+shift)%3;return enc(y)}).sort((a,b)=>a-b);
 assert(fam.has(S.join()),"missing orbit");
 let D=[0,1,2,3].filter(k=>k!==axis),T=Array(81).fill(0);base.forEach(w=>T[enc(w)]=1);let KT=pencil(D,T);
 for(let mask=0;mask<64;mask++){
  let R=Array(81).fill(0);S.forEach((v,i)=>R[v]=(mask>>i&1)?1:-1);let KR=pencil(D,R);
  let by=Array.from({length:27},()=>[]);
  for(let c=0;c<81;c++){let non=KR[c].map((v,i)=>v?i:-1).filter(i=>i>=0);if(!non.length)continue;
    assert(non.every(i=>i%27===non[0]%27),"nonlocal column");
    let block=Math.floor(c/27), u=unit(block), coef=u[0]===0?KR[c][27+non[0]%27]/u[1]:KR[c][non[0]%27]/u[0];
    assert(Math.abs(coef)===1&&u.every((v,j)=>KR[c][27*j+non[0]%27]===v*coef),"nonunit");
    by[non[0]%27].push({c,block,coef});
  }
  let rank=0;for(const a of by){assert(new Set(a.map(z=>z.block)).size===a.length,"duplicate block");rank+=Math.min(a.length,2)}
  assert(rank===48,"bad R rank");
  // A rank-48 unit minor exists: local independent signed columns have minors ±1.
  let found=false;
  for(const v of by.filter(a=>a.length===3)){
    let Rimage=Array(54).fill(0),Timage=Array(54).fill(0);
    for(const {c,coef} of v)for(let k=0;k<54;k++){Rimage[k]+=coef*KR[c][k];Timage[k]+=coef*KT[c][k]}
    assert(Rimage.every(x=>x===0),"right kernel");
    if(Timage.some((z,k)=>Math.abs(z)===1&&by[k%27].length===0&&KR.every(col=>col[k]===0))) {found=true;break;}
  }
  assert(found,"no derivative witness");certified++;
 }
}
assert(certified===1536,"bad signed orbit count");console.log("Certified all 1536 signed support patterns by unit pencil minor");

// Independent census allowing repeated sources/sinks (no Smith-based distinctness assumption).
{
const cuts=[[0,1,2,3],[0,2,1,3],[0,3,1,2]],maps=cuts.map(([a,b,c,e])=>{
 let perm=[];for(const w of base)perm[3*w[c]+w[e]]=3*w[a]+w[b];
 return words.map(w=>[3*w[a]+w[b],perm[3*w[c]+w[e]]])
});
const inv=Array.from({length:9},()=>Array(9));maps[0].forEach(([r,c],i)=>inv[r][c]=i);
function pathTest(S,M){const ri=Array(9).fill(0),ci=Array(9).fill(0);for(const i of S){let [r,c]=M[i];ri[r]++;ci[c]++}
 const O=new Set(Array.from({length:9},(_,i)=>i).filter(i=>ri[i]&&ci[i]));
 return O.size===3&&[...O].every(i=>ri[i]===1&&ci[i]===1)&&S.every(i=>{let [r,c]=M[i];return O.has(r)!==O.has(c)});
}
let cnt=[0,0,0];let equal=new Set();
for(let a=0;a<9;a++)for(let b=a+1;b<9;b++)for(let c=b+1;c<9;c++){
 let O=[a,b,c], outside=Array.from({length:9},(_,i)=>i).filter(i=>!O.includes(i));
 for(let s0 of outside)for(let s1 of outside)for(let s2 of outside){
  let dst=outside.filter(i=>i!==s0&&i!==s1&&i!==s2);
  for(let t0 of dst)for(let t1 of dst)for(let t2 of dst){
   let S=[inv[s0][a],inv[s1][b],inv[s2][c],inv[a][t0],inv[b][t1],inv[c][t2]];
   cnt[0]++;if(!pathTest(S,maps[1]))continue;cnt[1]++;if(!pathTest(S,maps[2]))continue;cnt[2]++;
   assert(maps.every(M=>new Set(S.map(i=>M[i][0])).size===6&&new Set(S.map(i=>M[i][1])).size===6),"repeated endpoint survives");
   equal.add(S.sort((a,b)=>a-b).join());
  }
 }
}
assert(cnt.join()==="819000,7464,96"&&equal.size===96,"loose enumeration counts");
assert(p.wits.every(s=>equal.has(s.join())),"inconsistent independent support census");
console.log("Loose path census",cnt);
}
