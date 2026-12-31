// Exact finite support verifier for the global ternary OA third-drop obstruction.
// This does not enumerate integer corrections, signs, or precision parameters.
const axes=[0,1,2,3], words=Array.from({length:81},(_,n)=>[Math.floor(n/27),Math.floor(n/9)%3,Math.floor(n/3)%3,n%3]);
const code=[];for(let s=0;s<3;s++)for(let t=0;t<3;t++)code.push([s,t,(s+t)%3,(2*s+t)%3]);
const pairs=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)pairs.push([i,j]);
const opp=pairs.map(S=>pairs.findIndex(T=>T.every(i=>!S.includes(i))));
const proj=(w,S)=>3*w[S[0]]+w[S[1]];
const id=w=>27*w[0]+9*w[1]+3*w[2]+w[3];
const mix=(w,c,S)=>axes.map(i=>S.includes(i)?w[i]:c[i]);
const keys=pairs.map(S=>{const m=new Map(code.map((c,i)=>[proj(c,S),i]));if(m.size!==9)throw Error("not OA");return m;});
const cw=pairs.map((S,i)=>words.map(w=>keys[i].get(proj(w,S))));
const Ds=[axes,...axes.map(i=>axes.filter(j=>j!==i))];
const Dwords=Ds.map(D=>words.filter(w=>axes.every(i=>D.includes(i)||w[i]===0)));
const Dpairs=Ds.map(D=>pairs.map((S,i)=>S.every(s=>D.includes(s))?i:-1).filter(i=>i>=0));
const passed={}, rejected={};let total=0;
for(let a=0;a<79;a++)for(let b=a+1;b<80;b++)for(let c=b+1;c<81;c++){
  total++;const R=[a,b,c];
  if(pairs.some((S,i)=>S.includes(0)&&new Set(R.flatMap(r=>[cw[i][r],cw[opp[i]][r]])).size!==6))continue;
  const type=axes.map(i=>new Set(R.map(r=>words[r][i])).size).sort().join("");
  passed[type]=(passed[type]||0)+1;
  const nz=new Set();for(let i=0;i<6;i++)if(pairs[i].includes(0))for(const r of R)
    nz.add(id(mix(code[cw[opp[i]][r]],code[cw[i][r]],pairs[i])));
  const F=pairs.map((S,i)=>new Set(R.map(r=>proj(code[cw[opp[i]][r]],S))));
  let certified=false;
  for(let k=0;k<Ds.length&&!certified;k++){
    const D=Ds[k], W=Dwords[k], PS=Dpairs[k];
    const safe=W.filter(w=>PS.every(i=>!F[i].has(proj(w,pairs[i]))));
    if(safe.length!==6)continue;
    for(const z of safe){for(const w of W){
      let zero=false,nonzero=false;
      for(const i of PS){
        const S=pairs[i];if(!F[i].has(proj(w,S)))continue;
        if(D.every(j=>S.includes(j)||z[j]===w[j])) {
          const cell=id(mix(w,code[keys[i].get(proj(z,S))],S));
          if(nz.has(cell))nonzero=true;
        }else zero=true;
      }
      if(zero&&nonzero){certified=true;break;}
    }if(certified)break;}
  }
  if(certified)rejected[type]=(rejected[type]||0)+1;
  else throw Error("unexcluded support "+R);
}
const expected={"1333":24,"2223":72,"2333":72};
if(total!==85320||Object.keys(expected).some(k=>passed[k]!==expected[k]||rejected[k]!==expected[k])||Object.keys(passed).length!==3)throw Error("counts mismatch");
const result={total,passed,rejected};
export {result};
