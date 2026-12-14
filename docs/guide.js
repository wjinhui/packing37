'use strict';
const zh = document.documentElement.lang === 'zh-CN';
const el = id => document.getElementById(id);
const set = (id, attrs) => Object.entries(attrs).forEach(([k,v]) => el(id).setAttribute(k, v));
const text = (id, s) => el(id).textContent = s;
const deg = Math.PI / 180, B = 0.5 / Math.sin(10 * deg), C = B - 1/B;
const ink = '#173448', blue = '#147d83', gold = '#e5a84c';
const circle = (x,y,r,fill=ink) => `<circle cx="${x}" cy="${y}" r="${r}" fill="${fill}"/>`;
const label = (x,y,t) => `<text x="${x}" y="${y}" text-anchor="middle">${t}</text>`;
const line = (x,y,a,b,color=ink,width=1.5) => `<line x1="${x}" y1="${y}" x2="${a}" y2="${b}" stroke="${color}" stroke-width="${width}"/>`;
function watch(id, draw) {
  const update = () => draw(Number(el(id).value));
  el(id).addEventListener('input', update);
  update();
}
function packing() {
  let s = circle(0,0,B+.5,'white') + circle(0,0,.5,'#fae2b9');
  for (const [n,r,a] of [[6,1,0],[6,2*Math.cos(10*deg),10],[6,B-1,40],[18,B,0]]) {
    for (let j=0; j<n; j++) {
      const t = (a+j*360/n)*deg;
      s += circle(r*Math.cos(t),-r*Math.sin(t),.5,n===18?'#a1d9d4':'#fae2b9');
    }
  }
  el('packing').innerHTML = `<g stroke="${ink}" stroke-width=".014">${s}</g>`;
}
packing();

// A cropped view with a fixed, common scale for all radii and distances.
const scale = 189, rim = 380, axis = 238, origin = rim-B*scale;
for (const id of ['clipCircle','boundary']) set(id,{cx:origin,cy:axis,r:B*scale});
function project(r) {
  const px = origin+scale*r, mx = (px+rim)/2;
  // Subtract the equations OQ² = B² and PQ² = 1.
  const a = (B*B+r*r-1)/(2*r), qx = origin+scale*a, qy = axis-scale*Math.sqrt(B*B-a*a);
  const gap = a-(B+r)/2, distance = Math.hypot(B-a,(axis-qy)/scale);
  for (const id of ['unit','hole']) set(id,{cx:px,cy:axis,r:scale});
  set('handle',{cx:px,cy:axis}); set('pName',{x:px-15,y:axis+32});
  set('q',{cx:qx,cy:qy}); set('qName',{x:qx+9,y:qy-6});
  set('triangle',{d:`M${px} ${axis}L${qx} ${qy}L${rim} ${axis}`});
  set('fold',{d:`M${mx} 0V328`}); set('foldName',{x:mx+7,y:315});
  set('danger',{x:mx});
  text('radius',r.toFixed(5));
  text('verdict',Math.abs(gap)<1e-10 ? (zh ? 'Q 恰好在折痕上。外推前后，距离相等。' : 'Q is on the fold. The two distances are equal.') : gap>0 ? (zh ? 'Q 还在折痕右边。推到 P′ 后，两点就离得太近了。' : 'Q is right of the fold. P′ would be too close.') : (zh ? '连最靠右的 Q 都在折痕左边了。可以放心把 P 推到边界。' : 'Even this rightmost Q is left of the fold. The move is safe.'));
  text('numbers',zh ? `PQ = 1 · P′Q = ${distance.toFixed(5)} · Q 离折痕 ${Math.abs(gap).toFixed(5)} 个单位` : `PQ = 1   ·   P′Q = ${distance.toFixed(5)}   ·   Q is ${Math.abs(gap).toFixed(5)} units from the fold`);
}
watch('r',project);
function moveP(r) {
  el('r').value = r;
  project(r===C ? C : Number(el('r').value));
}
for (const b of document.querySelectorAll('[data-r]')) b.onclick = () => moveP(b.dataset.r==='cut' ? C : Number(b.dataset.r));
const handle = el('handle');
let offset = 0;
function localX(e) {
  return new DOMPoint(e.clientX,e.clientY).matrixTransform(el('rim').getScreenCTM().inverse()).x;
}
handle.onpointerdown = e => {
  offset = localX(e)-handle.cx.baseVal.value;
  handle.setPointerCapture(e.pointerId);
};
handle.onpointermove = e => {
  if (!handle.hasPointerCapture(e.pointerId)) return;
  const r = (localX(e)-offset-origin)/scale;
  moveP(Math.abs(r-C)<.012 ? C : r);
};
function triangles() {
  const x = 25, y = 172, k = 145, p = x+k*C, end = x+k*B, m = (end+p)/2;
  const top = y-k*Math.sqrt(1-((B-C)/2)**2);
  el('triangles').innerHTML = `<path d="M${x} ${y}L${m} ${top}V${y}Z" fill="#d5ebe7" stroke="${ink}"/><path d="M${p} ${y}L${m} ${top}V${y}Z" fill="#f2cb83" stroke="${ink}"/>` +
    line(m,top,end,y,blue)+line(p,y,end,y)+line(m,top,m,y)+line(m-9,y-9,m,y-9)+line(m-9,y,m-9,y-9)+
    label(x,y+24,'O')+label(p-6,y+24,'P')+label(end+6,y+24,'P′')+label(m,y+24,'M')+label(m,top-9,'Q')+label(213,82,'B')+label(p-7,112,'1');
}
triangles();
// Ideal geometry for the three disks. The paper rounds only in the certificate.
const gapAngle = (r,s) => Math.acos((r*r+s*s-1)/(2*r*s))/deg;
const free = 2*Math.cos(10*deg);
function wedge(r) {
  const g = gapAngle(B,r), extra = 2*g-20, x = 260, y = 276, k = 79;
  const ray = (t,r) => [x+k*r*Math.sin(t*deg),y-k*r*Math.cos(t*deg)];
  let drawing = `<path d="M${ray(-35,B)} A${k*B} ${k*B} 0 0 1 ${ray(35,B)}" stroke="#6d8c98" fill="none"/>`;
  const disks = [[0,r,'#fbe0a9'],[-g,B,'#b4e3e2'],[g,B,'#b4e3e2']];
  for (const [t,d,c] of disks) drawing+=`<g stroke="${ink}">${circle(...ray(t,d),k/2,c)}</g>`;
  for (const sign of [-1,1]) {
    drawing+=`<g stroke-dasharray="4 4">${line(x,y,...ray(10*sign,B),'#74888c')}</g>`;
    const [u,v]=ray(sign*g,B);
    drawing+=line(x,y,u,v,blue)+line(x,y-r*k,u,v)+circle(u,v,4)+label(u+sign*62,v+5,zh?'蓝':'Blue');
  }
  const left=x-5*g, right=x+5*g;
  drawing+=line(x,y,x,y-r*k)+circle(x,y-r*k,4)+circle(x,y,3)+label(x-19,y,'O');
  drawing+=line(left,307,left+50,307,blue,14)+line(right-50,307,right,307,blue,14)+line(left+50,307,right-50,307,gold,14)+label(left+8,339,'10°')+label(right-8,339,'10°')+label(x,339,`${extra.toFixed(1)}°`);
  el('charge').innerHTML=drawing;
  text('goldR',r.toFixed(5));
  text('cost',zh?`每边 ${g.toFixed(2)}°，两个蓝点相隔 ${(2*g).toFixed(2)}°。扣掉原来的 20°，金点多用了 ${extra.toFixed(2)}°。`:`${g.toFixed(2)}° on each side. The gap is ${(2*g).toFixed(2)}°, or ${extra.toFixed(2)}° beyond the original 20°.`);
}
watch('gold',v=>wedge(free+(C-free)*v/1000));
el('touch').onclick=()=>{el('gold').value=0;wedge(free);};
el('sixteen').onclick=()=>{
  const r=B*Math.cos(16*deg)-Math.sqrt(1-(B*Math.sin(16*deg))**2);
  el('gold').value=1000*(r-free)/(C-free);wedge(r);
};

const L=1.969620,H=2.532100;
const distance=(r,s)=>Math.sqrt(r*r+s*s-2*r*s*Math.cos(20*deg));
const radius=id=>L+(H-L)*Number(el(id).value)/1000;
function rays() {
  const r=radius('ra'),s=radius('rb'), d=distance(r,s);
  const point=(sign,t)=>[38+171*t*Math.cos(10*deg),120+sign*171*t*Math.sin(10*deg)];
  let drawing=label(23,126,'O')+label(154,127,'20°');
  for (const sign of [-1,1]) {
    drawing+=line(38,120,...point(sign,H),'#8da5a6')+line(...point(sign,L),...point(sign,H),sign<0?blue:gold,8);
    for (const [t,name] of [[L,'L'],[H,'H']]) {
      const [x,y]=point(sign,t);drawing+=circle(x,y,3)+label(x,y+sign*21+6,name);
    }
  }
  const u=point(-1,r),v=point(1,s);
  drawing+=line(...u,...v,ink,2)+circle(...u,7)+circle(...v,7)+label(307,120,`d = ${d.toFixed(5)}`)+label(306,72,'r')+label(306,180,'s');
  el('rays').innerHTML=drawing;
  text('rv',r.toFixed(5));text('sv',s.toFixed(5));
  text('far',zh?`两点相距 ${d.toFixed(5)}，还差 ${(1-d).toFixed(5)} 才够 1。`:`Distance ${d.toFixed(5)}. Still ${(1-d).toFixed(5)} short of one.`);
}
for(const [id,other,button] of [['ra','rb','endR'],['rb','ra','endS']]) {
  watch(id,rays);
  el(button).onclick=()=>{
    const t=radius(other);el(id).value=distance(L,t)>distance(H,t)?0:1000;rays();
  };
}
el('resetRays').onclick=()=>{el('ra').value=225;el('rb').value=755;rays();};
for(const [a,r] of [['L',L],['H',H]]) for(const [b,s] of [['L',L],['H',H]]) {
  el('corners').insertAdjacentHTML('beforeend',`<tr><td>(${a}, ${b})</td><td>${distance(r,s).toFixed(5)}</td><td>${gapAngle(r,s).toFixed(3)}°</td></tr>`);
}
// The same polar data drawn as a triangle and as radius-labelled ticks.
function polar(r) {
  const origin=[83,206], point=(a,d)=>[83+158*d*Math.cos(a*deg),206-158*d*Math.sin(a*deg)];
  const A=point(0,1), M=point(20,r), Z=point(60,1);
  const am=Math.hypot(M[0]-A[0],M[1]-A[1])/158;
  const mz=Math.hypot(M[0]-Z[0],M[1]-Z[1])/158;
  let s=label(63,212,'O')+line(...origin,...A)+line(...origin,...Z)+line(...origin,...point(20,2.45),'#a9bdbf');
  s+=line(...A,...Z,blue,3)+line(...A,...M,am<1?'#b44b35':blue,3)+line(...M,...Z,mz<1?'#b44b35':blue,3);
  s+=circle(...A,5)+circle(...Z,5)+circle(...M,7,gold)+label(A[0]+16,A[1]+7,'A')+label(Z[0],Z[1]-12,'Z')+label(M[0]+17,M[1]-9,'M');
  s+=line(46,274,474,274);
  for(const [x,name,angle,radius] of [[56,'A',0,1],[192,'M',20,r.toFixed(3)],[464,'Z',60,1]]) {
    s+=circle(x,274,6,name==='M'?gold:ink)+label(x,258,`${name} · ${angle}°`)+label(x,306,`r = ${radius}`);
  }
  el('polar').innerHTML=s;
  text('radialValue',r.toFixed(3));
  text('spacing',`AM = ${am.toFixed(3)} · MZ = ${mz.toFixed(3)} · AZ = 1. `+(Math.min(am,mz)<1 ? (zh?'红边短于 1，放不下。':'Red edges are shorter than one.') : (zh?'三条边都够长。':'All three pairs fit.')));
}
watch('radial',polar);
for (const [id,r] of [['inward',1],['outward',2]]) el(id).onclick=()=>{el('radial').value=r;polar(r);};
watch('theta',t => {
  const x = 68, y = 160, k = 131, a = x+k*Math.cos(t*deg), b = y-k*Math.sin(t*deg);
  el('three').innerHTML = `<path d="M${x+k} ${y} A${k} ${k} 0 0 0 ${x} ${y-k}" stroke="#87b4b3" fill="none"/>`+
    line(x,y,x+2*k,y)+line(x,y,a,b)+line(a,b,x+k,y,'#b44b35',3)+circle(x,y,3)+circle(x+k,y,6,gold)+circle(x+2*k,y,6,blue)+circle(a,b,4)+label(x,190,'O')+label(x+k,190,(zh ? '首点' : 'First'))+label(x+2*k,190,(zh ? '中间点' : 'Middle'))+label(a+34,b-10,(zh ? '末点' : 'Last'));
  text('angle',`${t}°`); text('chord',zh ? `首尾距离：${(2*Math.sin(t*deg/2)).toFixed(3)}。${t<60?'两对相邻点都放得下，首尾却离得太近。':'这条弦已经至少有一个单位长。'}` : `First to last: ${(2*Math.sin(t*deg/2)).toFixed(3)}. ${t<60?'Too close, although both adjacent pairs fit.':'The chord is at least one unit long.'}`);
});
el('sixty').onclick = () => {el('theta').value=60;el('theta').dispatchEvent(new Event('input'));};
function rulers() {
  const m = Number(el('position').value), q = Number(el('fee').value);
  const start = 52, k = 5.1, x = start+k*m, right = x+k*q, mid = (x+right)/2;
  const end = start+k*60, z = end+k*q;
  let s = label(87,21,zh?'原角度':'Angle')+label(87,132,zh?'时间':'Time');
  s += line(start,65,end,65,blue,5)+line(start,158,z,158,blue,5);
  s += `<path d="M${x} 65L${x} 158H${right}Z" fill="#fae2b9"/>`;
  s += line(end,65,z,158,'#789b9a')+line(x,158,right,158,gold,14);
  for (const [y,last,mark,value,total] of [[65,end,x,m,60],[158,z,mid,m+q/2,60+q]]) {
    s+=circle(start,y,5)+circle(last,y,5)+circle(mark,y,5)+label(start,y-16,'A 0°')+label(last,y-16,'Z '+total+'°')+label(mark,y+30,'M '+value+'°');
  }
  el('time').innerHTML=s;
  text('posValue',m+'°');text('middle',q+'°');
  const sum = `A → M: ${m}° + ${q/2}° = ${m+q/2}°; M → Z: ${60-m}° + ${q/2}° = ${60-m+q/2}°.`;
  text('elapsed',sum+` A → Z: ${m+q/2}° + ${60-m+q/2}° = ${60+q}°.`);
}
watch('fee',rulers);watch('position',rulers);
el('atStart').onclick=()=>{el('position').value=0;rulers();};
el('resetTime').onclick=()=>{el('position').value=20;el('fee').value=10;rulers();};
function seam() {
  const a=Number(el('first').value), z=Number(el('shift').value), x=t=>152+21*t;
  let art=line(x(0),16,x(0),128,'#97a9aa')+
    line(x(-6),45,x(2),45,'#84ccc6',24)+line(x(a-4),92,x(a+4),92,gold,24)+
    label(x(-2),24,'358°')+label(x(a),73,a+'°');
  const gapEnd=a-4;
  if(gapEnd>=2)art+=`<rect x="${x(2)}" y="119" width="${(gapEnd-2)*21}" height="9" fill="#cfe9d7"/>`;
  art+=line(x(z),10,x(z),142,'#663896',3)+label(x(z),157,(zh?'窗口左端 z = ':'window z = ')+z+'°');
  el('join').innerHTML=art;
  text('firstValue',a+'°');text('shiftValue',z+'°');
  const upper=a-4, lower=2;
  const message=zh
    ? (upper<lower?`两段弧本身重叠，因此没有 360° 窗口能同时装下它们。`:z<lower?`窗口太靠左；要让两段弧都装进同一圈，必须有 ${lower}° ≤ z ≤ ${upper.toFixed(1)}°。`:z>upper?`窗口太靠右；要让两段弧都装进同一圈，必须有 ${lower}° ≤ z ≤ ${upper.toFixed(1)}°。`:`两段弧都装进窗口 [${z}°, ${z+360}°]。列表接缝和锚点仍固定在 0°/360°。`)
    : (upper<lower?`The arcs overlap, so no 360° window can contain both.`:z<lower?`The window is too far left. To hold both arcs, ${lower}° ≤ z ≤ ${upper.toFixed(1)}°.`:z>upper?`The window is too far right. To hold both arcs, ${lower}° ≤ z ≤ ${upper.toFixed(1)}°.`:`Both arcs fit inside [${z}°, ${z+360}°]. The list cut and anchor stay at 0°/360°.`);
  text('fit',message);
}
watch('first',seam);watch('shift',seam);
