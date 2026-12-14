'use strict';
// These demonstrations share the drawing primitives in guide.js.
(() => {
  const tr = (cn, en) => zh ? cn : en;
  const fmt = n => `${Number(n.toFixed(2))}°`;
  const gaps = [[60,0],[0,gapAngle(2,2)]];
  let card, history, sources, hidden;
  const point = (r,a) => [232+83*r*Math.cos(a*deg),196-83*r*Math.sin(a*deg)];
  function restart() {
    card = [60,0];
    history = [{r:1, a:0}];
    sources = [0,0];
    hidden = false;
    draw();
  }
  function add(j) {
    const a = card[j];
    if (a>=360) return;
    // Only the two numbers and the next radius participate in this update.
    card = card.map((bound,i) => {
      const fresh = a+gaps[j][i];
      if (fresh>bound) sources[i]=history.length;
      return Math.max(bound,fresh);
    });
    history.push({r:j+1,a});
    draw();
  }
  function draw() {
    const last = history.at(-1);
    let s = line(232,196,420,196,'#a7baba') + circle(232,196,3);
    for (const r of [1,2]) s+=`<circle cx="232" cy="196" r="${83*r}" fill="none" stroke="#abc6c1" stroke-width="2"/>`;
    if(!hidden) history.forEach(({r,a},i)=>{
      const [x,y]=point(r,a);
      s+=circle(x,y,12,i===history.length-1?blue:ink)+`<g style="fill:white;font-size:15px">${label(x,y+5,i+1)}</g>`;
    });
    for (const i of [0,1]) {
      const radius=i+1, a=card[i], btn=el('place'+radius);
      btn.disabled=a>=360;
      btn.textContent=tr(`半径 ${radius} · ${fmt(a)}`,`Radius ${radius} · ${fmt(a)}`);
      const source=history[sources[i]];
      text('why'+radius,hidden?'':tr(`第 ${sources[i]+1} 点给出 `,`Point ${sources[i]+1} gives `)+`${fmt(source.a)} + ${fmt(gaps[source.r-1][i])}`);
      if (a<360) {
        const [x,y]=point(radius,a);
        s+=`<circle cx="${x}" cy="${y}" r="14" stroke="#b76306" fill="#ffe7ac" stroke-width="2" stroke-dasharray="4 2"/>`+label(x,y+6,'+');
      }
    }
    el('rings').innerHTML=s;
    text('forget',hidden?tr('还原历史','Reveal history'):tr('擦掉历史','Hide history'));
    el('forget').setAttribute('aria-pressed',String(hidden));
    const full=card.every(v=>v>=360);
    text('recent',full?tr('两项都到了 360° 以外。这一轮结束。','Both entries reached 360°. This run ends here.'):tr(`第 ${history.length} 点放在 ${fmt(last.a)}。虚线圈标出两个选择中仍在本圈的落点。`,`Point ${history.length} is at ${fmt(last.a)}. Dashed circles show next choices within this turn.`));
  }
  el('place1').onclick=()=>add(0);
  el('place2').onclick=()=>add(1);
  el('forget').onclick=()=>{hidden=!hidden;draw();};
  el('restart').onclick=restart;
  restart();

  const samples=[[[.1,385],[.5,373],[1,362],[1.5,354],[2,348]],[[.5,365],[1.5,350]]];
  // Merge both earliest schedules without rounding individual gaps.
  const marks = Array.from({length: 301}, (_,i)=>[60*i,gaps[1][1]*i]).flat().sort((a,b)=>a-b);
  let pace=19.5;
  const miss=()=>marks.findIndex((time,i)=>time>i*pace+1e-9)+1;
  function reserve(n) {
    const end=Math.min(n,miss()), dx=440/n;
    let s=line(20,156,460,156)+label(240,21,`${pace.toFixed(2)}° `+tr('每步','per step'));
    for(let i=0;i<end;i++) {
      const left=i*pace-marks[i], x=20+(i+0.5)*dx;
      s+=line(x,156,x,156-left*5,left<0?'#b44b35':blue,dx*.75);
      if(i===end-1) s+=circle(x,156-left*5,4,left<0?'#b44b35':ink);
    }
    el('reserve').innerHTML=s+label(25,202,'1')+label(448,202,n);
    text('depthVal',n);
    const limit=(end-1)*pace;
    text('bank',tr(`第 ${end} 个标记最早在 ${marks[end-1].toFixed(3)}°，截止 ${limit.toFixed(3)}°。`,`Mark ${end} arrives at ${marks[end-1].toFixed(3)}°, deadline ${limit.toFixed(3)}°. `)+(n>=miss()?tr('第一次迟到，搜索停止。','First miss. Stop here.'):tr('到这里全部准时。','All on time so far.')));
  }
  watch('depth',reserve);
  for(const [id,value] of [['slow',19.5],['slower',19.53]]) el(id).onclick=()=>{pace=value;reserve(+el('depth').value);};
  el('miss').onclick=()=>{el('depth').value=miss();reserve(miss());};
  const toy=[0,60,145,190,270], period=300, step=64;
  function clock() {
    const start=Number(el('clockStart').value), ordered=toy.map((_,i)=>toy[(start+i+1)%5]+(start+i+1>=5?period:0));
    const gaps=ordered.map((v,i)=>v-(i?ordered[i-1]:toy[start]));
    const cumulative=gaps.map((_,i)=>gaps.slice(0,i+1).reduce((a,b)=>a+b,0));
    const x=i=>55+88*i, y=v=>226-0.55*v;
    let s=line(55,226,470,226,'#a6b9b9',2)+line(55,34,55,226,'#a6b9b9',2);
    s+=`<path d="${cumulative.map((v,i)=>(i?'L':'M')+x(i)+' '+y(v)).join(' ')}" fill="none" stroke="${blue}" stroke-width="3"/>`;
    for(let i=0;i<5;i++) {
      const deadline=(i+1)*step;
      s+=circle(x(i),y(cumulative[i]),6,blue)+circle(x(i),y(deadline),4,'#d69438')+line(x(i),y(cumulative[i]),x(i),y(deadline),'#aab8b9',1);
      if(i>0)s+=label((x(i-1)+x(i))/2,(y(cumulative[i-1])+y(cumulative[i]))/2-9,fmt(gaps[i]));
      s+=label(x(i),250,`${tr('累计','cum.')} ${fmt(cumulative[i])}`)+label(x(i),48,`${tr('时钟','clock')} ${fmt(deadline)}`);
      if(i>0)s+=line(x(i-1),y(cumulative[i-1]),x(i),y(cumulative[i]),cumulative[i]>deadline?'#b44b35':blue,2);
    }
    el('clock').innerHTML=s;text('clockStartValue',fmt(toy[start]));
    const bad=cumulative.findIndex((v,i)=>v>(i+1)*step);
    text('clockReport',bad<0?tr(`从 ${toy[start]} 出发，接下来的每个累计间隔都赶得上。单段仍可能超过 ${step}。`,`Starting at ${toy[start]}, every cumulative gap is on time. An individual gap may still exceed ${step}.`):tr(`从 ${toy[start]} 出发，走完 ${bad+1} 段后的累计到达时间是 ${cumulative[bad]}，超过时钟 ${(bad+1)*step}。`,`Starting at ${toy[start]}, after ${bad+1} gaps the cumulative arrival is ${cumulative[bad]}, past the clock at ${(bad+1)*step}.`));
  }
  watch('clockStart',clock);

  function plot() {
    const price=Number(el('price').value), impossible=el('hard').checked;
    const data=samples[Number(impossible)];
    const x=f=>64+195*f, y=a=>178-4.3*(a-360);
    let s=`<rect x="64" y="178" width="195" height="132" fill="#d9eeea"/>`;
    for(const a of [330,345,360,375,390]) s+=line(64,y(a),474,y(a),'#c6d5d2',1)+label(33,y(a)+6,a+'°');
    for(const f of [0,.5,1,1.5,2]) s+=label(x(f),334,f);
    s+=line(64,34,64,310)+line(64,310,474,310)+line(x(1),178,x(1),310,blue)+label(153,278,tr('两项都过关','Both pass'));
    s+=label(105,24,tr('所需角度 A','Angle A'))+label(270,362,tr('总费用 F（份）','Total charge F'));
    const extent=price===0?1:Math.min(1,30/price);
    s+=line(x(1-extent),y(360+price*extent),x(1+extent),y(360-price*extent),'#794299',3)+circle(x(1),178,4);
    let min=Infinity, count=0;
    data.forEach(([f,a],i)=>{
      const slack=a-360+price*(f-1);
      min=Math.min(min,slack);
      if(slack<=0) count++;
      s+=circle(x(f),y(a),7,slack>0?blue:'#c04422')+label(x(f)+16,y(a)-8,i+1);
    });
    el('plane').innerHTML=s;
    text('priceValue',fmt(price));
    text('separation',count?tr(`还有 ${count} 个点在线上或下方，合账没有排除它们。`,`${count} point(s) on or below the line still pass.`):tr(`全部在线上方。最小超出量为 ${fmt(min)}。`,`All points lie above the line by at least ${fmt(min)}.`));
    el('workings').innerHTML=data.map(([f,a],i)=>`<tr><td>${i+1}</td><td>${f}</td><td>${a}°</td><td>${fmt(a+price*f)}</td></tr>`).join('');
    text('cap',fmt(360+price));
  }
  el('seamBad').onclick=()=>{el('first').value=3;el('shift').value=2;seam();};
  el('seamGood').onclick=()=>{el('first').value=8;el('shift').value=3;seam();};
  watch('price',plot);
  el('hard').onchange=plot;
  el('best').onclick=()=>{el('price').value=20;plot();};
})();
