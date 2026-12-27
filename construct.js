'use strict';
// Finite instances of the construction. Coordinates are [y1,...,yr,x].
// A row is [initial base, D-A, Z-A, outgoing connector height h].
// Paths contain both endpoints unless the comment says otherwise.
const key = a => a.join(',');
const inc = (a,i) => a.map((v,j) => v + (i === j ? 1 : 0));
const up = a => inc(a,a.length-1);
const down = a => a.map(v => v-1);
const base = ([b],t) => b.map((v,i) => v + (i === 1 ? t : i === 0 ? -t : 0));
const ret = (b,i) => b.map((v,j) => v + (j < i ? 1 : 0) +
                                      (i > b.length && j === 0 ? 1 : 0));

function ribbon(row,H,hin,low) {
  const [,d,z,hout] = row, r = row[0].length, a = [];
  const add = (y,x) => a.push([...y,x]);
  const across = (t,x,i,j) => {
    for (let k=i; k<=j; ++k) add(ret(base(row,t),k),x);
  };
  // Enter at the incoming column. Move back above the row to its first base.
  for (let x=hin; x>H+1; --x) across(d,x,1,r+1);
  for (let t=d; t>0; --t) {
    across(t,H+1,1,1);
    across(t-1,H+1,2,r+1);
    if (t>1) across(t-1,H+2,r+1,r+1);
  }
  if (d===0) across(0,H+1,1,r+1);
  // Descend and ascend at each base. At H, +e2 starts the next descent.
  for (let t=0; t<=z; ++t) {
    const b = base(row,t), l = low(b);
    for (let x=H; x>l; --x) across(t,x,1,x===l+1 ? r : r+1);
    for (let x=l; x<=(t===z ? hout : H); ++x) add(b,x);
  }
  return a;
}

function chamber(v,n,w) {
  return v.every((a,i) => a<n && w*a>(i+1)*n && (!i || a>v[i-1]));
}

// Search just two height levels, even when the distance is large.
// BFS replaces the detours of the existence proof in finite instances.
function bridge(source,target,n,w,used) {
  const r=w-2, h=source[r];
  if (h!==target[r]) throw Error('connector height');
  const start=up(source), end=target.map(v=>v+1);
  const ok = v => chamber(v,n,w) && !used.has(key(v));
  if (!ok(start) || !ok(end)) throw Error('blocked terminal');
  const queue=[start], prev=new Map([[key(start),-1]]);
  for (let i=0; i<queue.length; ++i) {
    const v=queue[i];
    if (key(v)===key(end)) {
      const path=[];
      for (let j=i; j>=0; j=prev.get(key(queue[j]))) path.push(queue[j]);
      return path.reverse();
    }
    // Resource guard for exploratory inputs. The supplied examples are small.
    if (i>50000) throw Error('search budget');
    const next=[v[r]===h+1 ? up(v) : down(v)];
    for (let j=0; j<r; ++j) next.push(inc(v,j));
    for (const u of next) if (!prev.has(key(u)) && ok(u)) {
      queue.push(u);
      prev.set(key(u),i);
    }
  }
  throw Error('no route');
}

function build(spec) {
  const {n,w,H,rows}=spec, m=rows.length;
  const floor = b => Math.max(Math.floor(n*(w-1)/w)+1,b[b.length-1]+1);
  const chains = low => rows.map((row,i) =>
    ribbon(row,H,rows[(i+m-1)%m][3],low));
  const raw=chains(floor), used=new Set();
  function reserve(a) {
    for (const v of a) {
      if (!chamber(v,n,w) || used.has(key(v))) throw Error('invalid site '+v);
      used.add(key(v));
    }
  }
  raw.forEach(reserve);
  const portals=raw.map((a,i)=>[up(a[a.length-1]),raw[(i+1)%m][0].map(v=>v+1)]);
  portals.forEach(reserve);
  const joins=raw.map((a,i)=>{
    portals[i].forEach(v=>used.delete(key(v)));
    const p=bridge(a[a.length-1],raw[(i+1)%m][0],n,w,used);
    reserve(p);
    return p;
  });
  // Each removed level shortens a circuit by w and its shift by one.
  let drop=(used.size/w-1)%n;
  const initial=drop;
  function low(b) {
    const l=floor(b), k=Math.min(drop,H-1-l);
    if (k<0 || !Number.isInteger(k)) throw Error('bad height');
    drop-=k;
    return l+k;
  }
  const result=[];
  chains(low).forEach((a,i)=>{
    for (const v of a) result.push(v);
    for (const v of joins[i]) result.push(v);
  });
  if (drop!==0) throw Error('insufficient slack');
  return {path:result,removed:initial,links:joins};
}

// Random access in the lifted code. The sum of coordinates modulo w
// is a step counter, but for lookup we store the actual accumulated shifts.
function encoder(spec) {
  const {n,w}=spec, {path,removed}=build(spec);
  const shifts=[];
  let s=0;
  for (let i=0; i<path.length; ++i) {
    shifts.push(s);
    if (path[(i+1)%path.length][0]<path[i][0]) ++s;
  }
  if (s%n!==1 || w*s!==path.length) throw Error('wrong shift');
  function at(i) {
    if (!Number.isSafeInteger(i) || i<0 || i>=n*path.length) throw RangeError('rank');
    const t=i%path.length, a=(Math.floor(i/path.length)+shifts[t])%n;
    return [a,...path[t].map(x=>(x+a)%n)].sort((u,v)=>u-v);
  }
  return {at,size:n*path.length,period:path.length,removed};
}

module.exports={build,encoder};
