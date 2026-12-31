// Exact integer graph check for the weighted ternary fold.
const idx=(i,j,k)=>9*i+3*j+k;
const word=i=>`${Math.floor(i/9)}${Math.floor(i/3)%3}${i%3}`;
const g=Array.from({length:27},()=>[]);
const add=(a,b)=>{g[a].push([b,1]);g[b].push([a,-1]);};
for(let t=0;t<3;t++) for(let s=0;s<3;s++){
  const a=(t+1)%3,b=(t+2)%3;
  add(idx(s,t,t),idx(s,a,b));
  add(idx(a,s,a),idx(t,s,b));
  add(idx(b,b,s),idx(t,a,s));
}
const seen=new Set(), components=[];
for(let u=0;u<27;u++){
  if(seen.has(u)) continue;
  const potential=new Map([[u,0]]),q=[u],cycles=new Set();
  seen.add(u);
  while(q.length){
    const x=q.shift();
    for(const [y,w] of g[x]){
      const z=potential.get(x)+w;
      if(!potential.has(y)){potential.set(y,z);seen.add(y);q.push(y);}
      else if(z!==potential.get(y)) cycles.add(Math.abs(z-potential.get(y)));
    }
  }
  components.push({words:[...potential.keys()].map(word).sort(),cycles:[...cycles].sort()});
}
const flat=components.flatMap(c=>c.words);
if(flat.length!==27 || new Set(flat).size!==27) throw Error("partition failure");
const free=components.filter(c=>c.cycles.length===0);
const torsion=components.filter(c=>c.cycles.length!==0);
if(free.length!==4 || free.map(c=>c.words.length).sort().join(",")!=="1,1,1,6") throw Error("free component failure");
if(torsion.length!==6 || torsion.some(c=>c.words.length!==3 || c.cycles.join(",")!=="3")) throw Error("cycle failure");
export {components};
