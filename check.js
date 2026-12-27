'use strict';
// Independent black-box check. Input is random access to sorted lists of
// occupied cells. No gap, chamber, lane, routing or orbit logic is used.
function check(n,w,size,at) {
  if (![n,w,size].every(Number.isSafeInteger) || !(0<w && w<n && size>=2))
    throw Error('bad sizes');
  const seen = new Set(), moves=Array(n).fill(0);
  const packed = n**w < Number.MAX_SAFE_INTEGER;
  function edge(a,b) {
    const lost=a.filter(i=>!b.includes(i)), found=b.filter(i=>!a.includes(i));
    if (lost.length!==1 || found.length!==1 || (lost[0]+1)%n!==found[0])
      throw Error('illegal move');
    moves[lost[0]]++;
  }
  let first,last;
  for (let i=0; i<size; ++i) {
    const v=at(i);
    if (!Array.isArray(v) || v.length!==w) throw Error('weight');
    let id=0;
    for (let j=0; j<w; ++j) {
      const x=v[j];
      if (!Number.isSafeInteger(x) || x<0 || x>=n || (j>0 && x<=v[j-1]))
        throw Error('index');
      if (packed) id=n*id+x;
    }
    if (!packed) id=v.join(',');
    if (seen.has(id)) throw Error('duplicate');
    seen.add(id);
    if (i) edge(last,v); else first=v;
    last=v;
  }
  edge(last,first);
  if (moves.some(m=>m*n!==size)) throw Error('balance');
  return moves[0];
}

function selfTest() {
  // Move a single particle around the ring, then damage different invariants.
  const ring=[[0],[1],[2],[3]];
  if (check(4,1,4,i=>ring[i])!==1) throw Error('control');
  for (const [a,msg] of [
    [ring.slice(0,3),'illegal move'], [ring.slice().reverse(),'illegal move'],
    [ring.concat([[0]]),'duplicate'], [[[0],[]],'weight'], [[[4],[0]],'index']
  ]) {
    let caught=false;
    try { check(4,1,a.length,i=>a[i]); } catch(e) { caught=e.message===msg; }
    if (!caught) throw Error('negative control: '+msg);
  }
}

function run(encoder,examples,log,build,compact,plans) {
  selfTest();
  for (const [k,spec] of examples.entries()) {
    const {n,w,expected}=spec, {at,size,period,removed}=encoder(spec);
    const {links}=build(spec);
    if (JSON.stringify({links,removed})!==JSON.stringify(plans[k]))
      throw Error('stored connector data differ');
    const index=compact(spec,plans[k]);
    if (index.size!==size || index.rank(Array.from({length:w},(_,j)=>j))!==-1)
      throw Error('compact index control');
    const m=check(n,w,size,i=>{
      const a=at(i), b=index.at(i);
      if (a.length!==b.length || a.some((x,j)=>x!==b[j]) || index.rank(a)!==i)
        throw Error('rank or unrank at '+i);
      return a;
    });
    if (size!==expected) throw Error('unexpected size');
    log('n='+n+' w='+w+' rows='+spec.rows.length+' removed='+removed+
        ' period='+period+' words='+size+' moves per cell='+m);
  }
  log('All checks passed.');
}

module.exports={check,run};
if (require.main===module) {
  const {encoder,build}=require('./construct.js');
  run(encoder,require('./examples.json'),console.log,build,require('./index.js').compact,
      require('./plans.json'));
}
