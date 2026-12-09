// Bike Live: "Countryside 3D" scenery.
// Builds an English-countryside scene along a GPX route with three.js:
// real terrain (AWS Terrain Tiles), OpenStreetMap roads, fields, hedges, walls, trees, woods and houses
// (via the Overpass API, cached on the device), plus sky, clouds, sun and shadows.
// Where OpenStreetMap has no detail, hedges and trees are filled in procedurally.
import * as THREE from 'https://cdn.jsdelivr.net/npm/three@0.187.0/build/three.module.js';

const TILE = 500, STEP = 12.5, TEX = 512, LOAD_R = 950, DROP_R = 1500, CORRIDOR = 350, CHUNK = 6000;
const DEM_Z = 13, DEM_URL = (z, x, y) => `https://s3.amazonaws.com/elevation-tiles-prod/terrarium/${z}/${x}/${y}.png`;
const OVERPASS = ['https://overpass-api.de/api/interpreter', 'https://overpass.private.coffee/api/interpreter'];
const idle = () => new Promise(r => requestAnimationFrame(() => setTimeout(r, 0)));   // let a frame be drawn between pieces of work

// ---------- small helpers ----------
function rng(seed) { let s = (seed >>> 0) || 1; return () => { s ^= s << 13; s >>>= 0; s ^= s >> 17; s ^= s << 5; s >>>= 0; return s / 4294967296; }; }
function hash2(x, z) { let h = Math.imul((x | 0) ^ 0x9e3779b9, 0x85ebca6b) ^ Math.imul((z | 0) + 0x632be5ab, 0xc2b2ae35); h ^= h >>> 15; return (h >>> 0) / 4294967296; }
const idHash = id => hash2(id % 1e6, Math.floor(id / 1e6));
function pip(x, z, rings) {   // even-odd point in polygon (rings: arrays of [x,z])
  let inside = false;
  for (const r of rings) for (let i = 0, j = r.length - 1; i < r.length; j = i++) {
    const [xi, zi] = r[i], [xj, zj] = r[j];
    if ((zi > z) !== (zj > z) && x < (xj - xi) * (z - zi) / (zj - zi) + xi) inside = !inside;
  }
  return inside;
}
function bboxOf(pts) { let a = Infinity, b = Infinity, c = -Infinity, d = -Infinity; for (const [x, z] of pts) { if (x < a) a = x; if (z < b) b = z; if (x > c) c = x; if (z > d) d = z; } return [a, b, c, d]; }
function densify(pts, step) {
  const out = [];
  for (let i = 0; i < pts.length - 1; i++) {
    const [x0, z0] = pts[i], [x1, z1] = pts[i + 1], L = Math.hypot(x1 - x0, z1 - z0), n = Math.max(1, Math.ceil(L / step));
    for (let k = 0; k < n; k++) out.push([x0 + (x1 - x0) * k / n, z0 + (z1 - z0) * k / n]);
  }
  if (pts.length) out.push(pts[pts.length - 1]);
  return out;
}
function segDist(px, pz, ax, az, bx, bz) {
  const dx = bx - ax, dz = bz - az, L2 = dx * dx + dz * dz;
  let t = L2 ? ((px - ax) * dx + (pz - az) * dz) / L2 : 0; t = Math.max(0, Math.min(1, t));
  return Math.hypot(px - ax - t * dx, pz - az - t * dz);
}

// ---------- procedural textures ----------
function canvas(w, h) { const c = document.createElement('canvas'); c.width = w; c.height = h; return c; }
function noiseCanvas(size, seed, octaves, lo, hi, tint) {   // tileable value noise
  const c = canvas(size, size), g = c.getContext('2d'), im = g.createImageData(size, size), r = rng(seed);
  const layers = [];
  for (let o = 0; o < octaves; o++) { const n = 4 << o, a = new Float32Array(n * n); for (let i = 0; i < a.length; i++) a[i] = r(); layers.push([n, a]); }
  for (let y = 0; y < size; y++) for (let x = 0; x < size; x++) {
    let v = 0, amp = 1, tot = 0;
    for (const [n, a] of layers) {
      const fx = x / size * n, fy = y / size * n, ix = Math.floor(fx), iy = Math.floor(fy), tx = fx - ix, ty = fy - iy;
      const s = t => t * t * (3 - 2 * t), u = s(tx), w = s(ty);
      const g00 = a[(iy % n) * n + ix % n], g10 = a[(iy % n) * n + (ix + 1) % n], g01 = a[((iy + 1) % n) * n + ix % n], g11 = a[((iy + 1) % n) * n + (ix + 1) % n];
      v += amp * ((g00 * (1 - u) + g10 * u) * (1 - w) + (g01 * (1 - u) + g11 * u) * w); tot += amp; amp *= 0.55;
    }
    v = lo + (hi - lo) * (v / tot);
    const k = (y * size + x) * 4;
    if (tint) { im.data[k] = tint[0] * v; im.data[k + 1] = tint[1] * v; im.data[k + 2] = tint[2] * v; }
    else im.data[k] = im.data[k + 1] = im.data[k + 2] = 255 * v;
    im.data[k + 3] = 255;
  }
  g.putImageData(im, 0, 0);
  return c;
}
function tex(c, repeat) {
  const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace;
  if (repeat) { t.wrapS = t.wrapT = THREE.RepeatWrapping; }
  t.anisotropy = 4; return t;
}
function makeTextures() {
  const T = {};
  const det = noiseCanvas(256, 7, 5, 0, 1); T.detail = new THREE.CanvasTexture(det); T.detail.wrapS = T.detail.wrapT = THREE.RepeatWrapping; T.detail.colorSpace = THREE.NoColorSpace;
  T.mottle = noiseCanvas(256, 11, 4, 0.75, 1.15);
  // asphalt: plain lane, and one with a dashed white centre line
  const asph = (line) => {
    const c = noiseCanvas(128, line ? 21 : 23, 5, 0.33, 0.48, [255, 255, 255]), g = c.getContext('2d');
    g.fillStyle = 'rgba(40,40,40,0.25)'; g.fillRect(0, 0, 6, 128); g.fillRect(122, 0, 6, 128);
    if (line) { g.fillStyle = '#e8e6dc'; g.fillRect(62, 0, 4, 60); g.fillStyle = '#d8d6cc'; g.fillRect(3, 0, 2, 128); g.fillRect(123, 0, 2, 128); }
    return tex(c, true);
  };
  T.lane = asph(false); T.major = asph(true);
  const gr = noiseCanvas(128, 31, 5, 0.55, 0.8, [190, 165, 125]), gg = gr.getContext('2d');
  gg.fillStyle = 'rgba(90,110,60,0.55)'; gg.fillRect(56, 0, 16, 128); T.track = tex(gr, true);
  // hedge leaves
  const hc = noiseCanvas(128, 41, 6, 0.35, 1.0, [70, 105, 45]), hg = hc.getContext('2d'), hr = rng(5);
  for (let i = 0; i < 900; i++) { hg.fillStyle = `rgba(${20 + hr() * 60},${50 + hr() * 70},${15 + hr() * 25},${0.5 + hr() * 0.5})`; hg.beginPath(); hg.arc(hr() * 128, hr() * 128, 1 + hr() * 2.2, 0, 7); hg.fill(); }
  T.hedge = tex(hc, true);
  T.leaf = tex(noiseCanvas(128, 43, 6, 0.55, 1.1, [255, 255, 255]), true);
  // stone wall
  const sc = canvas(128, 64), sg = sc.getContext('2d'), sr = rng(9);
  sg.fillStyle = '#8f877a'; sg.fillRect(0, 0, 128, 64);
  for (let y = 0; y < 64; y += 10) for (let x = -(y % 20); x < 128; x += 16 + sr() * 10) { const v = 150 + sr() * 60; sg.fillStyle = `rgb(${v},${v - 8},${v - 20})`; sg.fillRect(x + 1, y + 1, 14 + sr() * 8, 8); }
  T.wall = tex(sc, true);
  // house wall bay (3 m x 3 m): light base (tinted per building), brick courses, one window
  const wc = canvas(128, 128), wg = wc.getContext('2d');
  wg.fillStyle = '#ffffff'; wg.fillRect(0, 0, 128, 128);
  wg.fillStyle = 'rgba(0,0,0,0.06)'; for (let y = 0; y < 128; y += 4) wg.fillRect(0, y, 128, 1);
  wg.fillStyle = '#f4f4f0'; wg.fillRect(38, 34, 52, 52);
  wg.fillStyle = '#2d3a46'; wg.fillRect(42, 38, 20, 44); wg.fillRect(66, 38, 20, 44);
  wg.fillStyle = 'rgba(160,190,215,0.35)'; wg.fillRect(42, 38, 20, 14); wg.fillRect(66, 38, 20, 14);
  T.house = tex(wc, true);
  const pc = canvas(64, 64), pg = pc.getContext('2d'); pg.fillStyle = '#ffffff'; pg.fillRect(0, 0, 64, 64);
  pg.fillStyle = 'rgba(0,0,0,0.07)'; for (let y = 0; y < 64; y += 3) pg.fillRect(0, y, 64, 1); for (let x = 0; x < 64; x += 8) pg.fillRect(x, 0, 1, 64);
  T.plain = tex(pc, true);
  const rc = noiseCanvas(64, 51, 3, 0.8, 1, [255, 255, 255]), rg = rc.getContext('2d');
  rg.fillStyle = 'rgba(0,0,0,0.22)'; for (let y = 0; y < 64; y += 6) rg.fillRect(0, y, 64, 1.5);
  T.roof = tex(rc, true);
  // cloud
  const cc = canvas(256, 128), cg = cc.getContext('2d'), cr = rng(77);
  for (let i = 0; i < 40; i++) {
    const x = 40 + cr() * 176, y = 50 + cr() * 40 - Math.abs(x - 128) * 0.15, r = 18 + cr() * 30;
    const gd = cg.createRadialGradient(x, y, 0, x, y, r); gd.addColorStop(0, 'rgba(255,255,255,0.55)'); gd.addColorStop(1, 'rgba(255,255,255,0)');
    cg.fillStyle = gd; cg.beginPath(); cg.arc(x, y, r, 0, 7); cg.fill();
  }
  T.cloud = tex(cc, false);
  return T;
}
// adds world-space detail noise so the ground stays crisp close up
function withDetail(mat, detail, strength) {
  mat.onBeforeCompile = sh => {
    sh.uniforms.detailMap = { value: detail };
    sh.vertexShader = sh.vertexShader.replace('#include <common>', '#include <common>\nvarying vec3 vWPos;')
      .replace('#include <begin_vertex>', '#include <begin_vertex>\nvWPos = (modelMatrix * vec4(transformed, 1.0)).xyz;');
    sh.fragmentShader = sh.fragmentShader.replace('#include <common>', '#include <common>\nvarying vec3 vWPos;\nuniform sampler2D detailMap;')
      .replace('#include <map_fragment>', `#include <map_fragment>
        float dn = texture2D(detailMap, vWPos.xz * 0.37).r * 0.5 + texture2D(detailMap, vWPos.xz * 0.061).r * 0.3 + texture2D(detailMap, vWPos.xz * 0.009).r * 0.2;
        diffuseColor.rgb *= ${(1 - strength).toFixed(2)} + ${(2 * strength).toFixed(2)} * dn;`);
  };
  return mat;
}

// leaf clumps on tree crowns: triplanar noise in world space (works with instancing)
function leafy(mat, detail) {
  mat.onBeforeCompile = sh => {
    sh.uniforms.detailMap = { value: detail };
    sh.vertexShader = sh.vertexShader.replace('#include <common>', '#include <common>\nvarying vec3 vLPos; varying vec3 vLNrm;')
      .replace('#include <begin_vertex>', `#include <begin_vertex>
        vec4 lp = vec4(transformed, 1.0);
        #ifdef USE_INSTANCING
          lp = instanceMatrix * lp;
        #endif
        vLPos = (modelMatrix * lp).xyz; vLNrm = normalize(normal);`);
    sh.fragmentShader = sh.fragmentShader.replace('#include <common>', '#include <common>\nvarying vec3 vLPos; varying vec3 vLNrm;\nuniform sampler2D detailMap;')
      .replace('#include <color_fragment>', `#include <color_fragment>
        vec3 bw = abs(vLNrm); bw /= (bw.x + bw.y + bw.z);
        float ln = texture2D(detailMap, vLPos.zy * 0.9).r * bw.x + texture2D(detailMap, vLPos.xz * 0.9).r * bw.y + texture2D(detailMap, vLPos.xy * 0.9).r * bw.z;
        float ln2 = texture2D(detailMap, vLPos.xz * 0.23 + vLPos.y * 0.2).r;
        diffuseColor.rgb *= 0.55 + 0.75 * ln * (0.6 + 0.6 * ln2);`);
  };
  return mat;
}

// ---------- ground paint colours ----------
const CROPS = ['#b9a75a', '#c8b871', '#8fae4c', '#7ea443', '#86684a', '#b59f6c', '#9db55a', '#cdbf4a'];
function areaStyle(t, id) {
  const r = idHash(id);
  const lu = t.landuse, nat = t.natural, lei = t.leisure;
  if (nat === 'water' || lu === 'reservoir' || lu === 'basin' || t.water) return { c: '#4c7598', z: 9 };
  if (lu === 'farmland') return { c: CROPS[Math.floor(r * CROPS.length)], z: 2, stripes: true, hedge: true };
  if (lu === 'meadow' || nat === 'grassland' || lu === 'grass' || lu === 'village_green' || lei === 'common') return { c: r < 0.5 ? '#7aa24c' : '#86ab55', z: 2, hedge: lu !== 'grass' && lu !== 'village_green' };
  if (lu === 'orchard') return { c: '#7e9f4c', z: 2, hedge: true, orchard: true };
  if (lu === 'forest' || nat === 'wood') return { c: '#4d5a2c', z: 3, wood: true };
  if (nat === 'scrub' || nat === 'heath') return { c: nat === 'heath' ? '#8a7d50' : '#6a7a3a', z: 3, scrub: nat === 'scrub' };
  if (lu === 'residential') return { c: '#8aa266', z: 1, gardens: true };
  if (lu === 'farmyard') return { c: '#9a917c', z: 3 };
  if (lu === 'commercial' || lu === 'industrial' || lu === 'retail' || lu === 'railway' || lu === 'construction') return { c: '#a3a098', z: 3 };
  if (lu === 'cemetery' || lu === 'allotments' || lei === 'park' || lei === 'garden') return { c: '#7fa253', z: 4 };
  if (lei === 'pitch' || lei === 'golf_course') return { c: '#6fae4a', z: 4, stripes: lei === 'pitch' };
  return null;
}
const ROADW = { motorway: 11, trunk: 10, primary: 8, secondary: 7, tertiary: 6, unclassified: 4.6, residential: 5.5, living_street: 4.6, service: 3.5, track: 3, motorway_link: 6, trunk_link: 6, primary_link: 6, secondary_link: 6, tertiary_link: 5 };
const MAJOR = new Set(['motorway', 'trunk', 'primary', 'secondary', 'tertiary', 'motorway_link', 'trunk_link', 'primary_link', 'secondary_link']);
const PATHS = new Set(['footway', 'path', 'cycleway', 'bridleway', 'steps', 'pedestrian']);

export function start(o) {
  const el = o.el, msg = o.msg || (() => {}), q = o.quality || 'normal';
  const geo = o.geo, total = o.total;
  const lat0 = geo[0].lat, lon0 = geo[0].lon, KZ = 6371008.8 * Math.PI / 180, KX = KZ * Math.cos(lat0 * Math.PI / 180);
  const toXZ = (lat, lon) => [(lon - lon0) * KX, -(lat - lat0) * KZ];
  const toLL = (x, z) => [lat0 - z / KZ, lon0 + x / KX];
  const posXZ = d => { const p = o.posAt(Math.max(0, Math.min(total, d))); return toXZ(p.lat, p.lon); };
  let stopped = false;

  // ----- renderer, scene, sky -----
  const renderer = new THREE.WebGLRenderer({ antialias: q !== 'fast', powerPreference: 'high-performance', stencil: true });
  renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, q === 'high' ? 2 : q === 'fast' ? 1 : 1.5));
  renderer.outputColorSpace = THREE.SRGBColorSpace;
  renderer.toneMapping = THREE.ACESFilmicToneMapping; renderer.toneMappingExposure = 1.05;
  renderer.shadowMap.enabled = q !== 'fast'; renderer.shadowMap.type = THREE.PCFSoftShadowMap;
  el.appendChild(renderer.domElement);
  renderer.domElement.style.cssText = 'position:absolute;inset:0;width:100%;height:100%;display:block';
  const scene = new THREE.Scene();
  const HORIZON = new THREE.Color('#dce6ee'), ZENITH = new THREE.Color('#4f86c9');
  scene.fog = new THREE.Fog(HORIZON, 120, 1300);
  const camera = new THREE.PerspectiveCamera(62, 16 / 9, 0.3, 6000);
  const sunDir = new THREE.Vector3().setFromSphericalCoords(1, THREE.MathUtils.degToRad(52), THREE.MathUtils.degToRad(200)).normalize();
  const sky = new THREE.Mesh(new THREE.SphereGeometry(5000, 32, 16), new THREE.ShaderMaterial({
    side: THREE.BackSide, depthWrite: false, fog: false,
    uniforms: { hz: { value: HORIZON }, zn: { value: ZENITH }, sun: { value: sunDir } },
    vertexShader: 'varying vec3 vD; void main(){ vD = normalize(position); gl_Position = projectionMatrix * modelViewMatrix * vec4(position,1.0); }',
    fragmentShader: `uniform vec3 hz; uniform vec3 zn; uniform vec3 sun; varying vec3 vD;
      void main(){ float h = max(vD.y, 0.0); vec3 c = mix(hz, zn, pow(h, 0.55));
        float s = max(dot(normalize(vD), sun), 0.0); c += vec3(1.0,0.95,0.85) * (pow(s, 900.0) * 3.0 + pow(s, 12.0) * 0.18);
        gl_FragColor = vec4(c, 1.0); }`
  }));
  sky.renderOrder = -1; scene.add(sky);
  const hemi = new THREE.HemisphereLight(0xcfe0f5, 0x5d6b3c, 1.15); scene.add(hemi);
  const sun = new THREE.DirectionalLight(0xfff0dc, 2.3); scene.add(sun); scene.add(sun.target);
  if (renderer.shadowMap.enabled) {
    sun.castShadow = true; const S = q === 'high' ? 2048 : 1536; sun.shadow.mapSize.set(S, S);
    Object.assign(sun.shadow.camera, { left: -90, right: 90, top: 90, bottom: -90, near: 1, far: 800 });
    sun.shadow.bias = -0.0015; sun.shadow.normalBias = 0.15;
  }
  const T = makeTextures();
  const clouds = new THREE.Group(); scene.add(clouds);
  { const r = rng(3), m = new THREE.SpriteMaterial({ map: T.cloud, fog: false, transparent: true, depthWrite: false, opacity: 0.9 });
    for (let i = 0; i < 70; i++) { const s = new THREE.Sprite(m), a = r() * Math.PI * 2, d = 600 + r() * 2900; s.position.set(Math.cos(a) * d, 380 + r() * 600, Math.sin(a) * d); const w = 500 + r() * 1000; s.scale.set(w, w * 0.45, 1); clouds.add(s); } }
  // rain: streaks falling in a box around the camera
  const RAIN_N = 2600, rainPos = new Float32Array(RAIN_N * 6), rainGeo = new THREE.BufferGeometry();
  { const r = rng(17); for (let i = 0; i < RAIN_N; i++) { const x = (r() - 0.5) * 70, y = r() * 30, z = (r() - 0.5) * 70; rainPos.set([x, y, z, x + 0.05, y + 0.55, z], i * 6); } }
  rainGeo.setAttribute('position', new THREE.BufferAttribute(rainPos, 3));
  const rain = new THREE.LineSegments(rainGeo, new THREE.LineBasicMaterial({ color: 0xb8c2cc, transparent: true, opacity: 0.45, fog: false })); rain.frustumCulled = false; rain.visible = false; scene.add(rain);
  const WX = {
    sunny:   { zn: '#4f86c9', hz: '#dce6ee', fog: [110, 900], sun: 2.3, sunCol: '#fff0dc', el: 52, az: 200, hemi: 1.15, sky: '#cfe0f5', clouds: 22, cCol: '#ffffff', cOp: 0.9, exp: 1.05, rain: false, wet: 1, shadow: true },
    cloudy:  { zn: '#8995a2', hz: '#c8ccd0', fog: [80, 780], sun: 0.45, sunCol: '#e8eaee', el: 55, az: 200, hemi: 1.6, sky: '#d6dbe0', clouds: 60, cCol: '#d9dce0', cOp: 0.95, exp: 1.0, rain: false, wet: 1, shadow: false },
    rain:    { zn: '#69737d', hz: '#a7aeb5', fog: [30, 420], sun: 0.25, sunCol: '#d8dde2', el: 55, az: 200, hemi: 1.35, sky: '#b9c0c7', clouds: 70, cCol: '#8f969d', cOp: 0.97, exp: 0.95, rain: true, wet: 0.62, shadow: false },
    mist:    { zn: '#b4bec7', hz: '#dfe3e6', fog: [6, 190], sun: 0.8, sunCol: '#fff6e8', el: 25, az: 120, hemi: 1.4, sky: '#e3e7ea', clouds: 8, cCol: '#ffffff', cOp: 0.6, exp: 1.05, rain: false, wet: 0.85, shadow: false },
    evening: { zn: '#3d5c96', hz: '#f0bf8e', fog: [140, 950], sun: 2.1, sunCol: '#ffb36b', el: 82, az: 262, hemi: 0.75, sky: '#f2c9a4', clouds: 20, cCol: '#ffd2b0', cOp: 0.85, exp: 1.0, rain: false, wet: 1, shadow: true },
  };
  let wx = WX.sunny;
  function setWeather(name) {
    wx = WX[name] || WX.sunny;
    ZENITH.set(wx.zn); HORIZON.set(wx.hz); scene.fog.color.set(wx.hz); scene.fog.near = wx.fog[0]; scene.fog.far = wx.fog[1];
    sunDir.setFromSphericalCoords(1, THREE.MathUtils.degToRad(wx.el), THREE.MathUtils.degToRad(wx.az)).normalize();
    sun.intensity = wx.sun; sun.color.set(wx.sunCol); sun.castShadow = renderer.shadowMap.enabled && wx.shadow;
    hemi.intensity = wx.hemi; hemi.color.set(wx.sky); renderer.toneMappingExposure = wx.exp;
    clouds.children.forEach((c, i) => { c.visible = i < wx.clouds; c.material.color.set(wx.cCol); c.material.opacity = wx.cOp; });
    { const cm = clouds.children[0].material, fogged = wx.rain || name === 'mist'; if (cm.fog !== fogged) { cm.fog = fogged; cm.needsUpdate = true; } }
    rain.visible = wx.rain;
    for (const k of ['lane', 'major', 'track']) M[k].color.setScalar(wx.wet);
  }
  // shared materials
  const M = {
    lane: new THREE.MeshLambertMaterial({ map: T.lane, polygonOffset: true, polygonOffsetFactor: -2, polygonOffsetUnits: -4 }),
    major: new THREE.MeshLambertMaterial({ map: T.major, polygonOffset: true, polygonOffsetFactor: -3, polygonOffsetUnits: -6 }),
    track: new THREE.MeshLambertMaterial({ map: T.track, polygonOffset: true, polygonOffsetFactor: -1, polygonOffsetUnits: -2 }),
    hedge: new THREE.MeshLambertMaterial({ map: T.hedge, vertexColors: true, side: THREE.DoubleSide }),
    wall: new THREE.MeshLambertMaterial({ map: T.wall }),
    house: new THREE.MeshLambertMaterial({ map: T.house, vertexColors: true }),
    plain: new THREE.MeshLambertMaterial({ map: T.plain, vertexColors: true }),
    roof: new THREE.MeshLambertMaterial({ map: T.roof, vertexColors: true, side: THREE.DoubleSide }),
    crown: leafy(new THREE.MeshLambertMaterial({ vertexColors: true }), T.detail),
    trunk: new THREE.MeshLambertMaterial({ color: 0x5a4632 }),
    bank: withDetail(new THREE.MeshLambertMaterial({ vertexColors: true, side: THREE.DoubleSide }), T.detail, 0.35),
    water: new THREE.MeshPhongMaterial({ color: 0x3f5f6e, specular: 0x9fb8c8, shininess: 90, transparent: true, opacity: 0.92 }),
  };
  // tree shapes (unit size): two lumpy broadleaf crowns, a conifer, a trunk
  const lumpy = (seed, detail = 2) => {
    // displaced icosphere; noise keyed by position so shared corners stay joined, then smoothed normals and leafy shading
    const g = new THREE.IcosahedronGeometry(1, detail), p = g.attributes.position, r = rng(seed), v = new THREE.Vector3();
    const bumps = []; for (let i = 0; i < 9; i++) bumps.push([new THREE.Vector3(r() - 0.5, r() * 0.7 - 0.15, r() - 0.5).normalize(), 0.12 + r() * 0.22]);
    const keyOf = v3 => Math.round(v3.x * 1e4) + ',' + Math.round(v3.y * 1e4) + ',' + Math.round(v3.z * 1e4);
    const keys = [], cols = [];
    for (let i = 0; i < p.count; i++) {
      v.fromBufferAttribute(p, i); const key = keyOf(v); keys.push(key);
      const n = v.clone().normalize(); let k = 0.8;
      for (const [b, st] of bumps) k += st * Math.pow(Math.max(0, n.dot(b)), 3);
      const hk = hash2(Math.round(v.x * 977), Math.round(v.y * 613) * 7 + Math.round(v.z * 331) + seed);
      k += (hk - 0.5) * 0.1; v.multiplyScalar(k); v.y *= 0.88; p.setXYZ(i, v.x, v.y, v.z);
      const shade = 0.62 + 0.38 * (n.y * 0.5 + 0.5) + (hk - 0.5) * 0.22; cols.push(shade, shade, shade * 0.97);
    }
    g.setAttribute('color', new THREE.Float32BufferAttribute(cols, 3));
    g.computeVertexNormals();
    const nrm = g.attributes.normal, acc = new Map();
    for (let i = 0; i < p.count; i++) { const a = acc.get(keys[i]) || [0, 0, 0]; a[0] += nrm.getX(i); a[1] += nrm.getY(i); a[2] += nrm.getZ(i); acc.set(keys[i], a); }
    for (let i = 0; i < p.count; i++) { const a = acc.get(keys[i]), l = Math.hypot(...a) || 1; nrm.setXYZ(i, a[0] / l, a[1] / l, a[2] / l); }
    return g;
  };
  const merge = parts => {   // join a few blobs into one crown shape (non-indexed geometries)
    const pos = [], nor = [], col = [], m3 = new THREE.Matrix3();
    for (const [geo, m] of parts) { const g = geo.clone().applyMatrix4(m); for (const [arr, at] of [[pos, 'position'], [nor, 'normal'], [col, 'color']]) arr.push(...g.attributes[at].array); g.dispose(); }
    const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setAttribute('normal', new THREE.Float32BufferAttribute(nor, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(col, 3)); return g;
  };
  const M4 = (x, y, z, s, sy) => new THREE.Matrix4().compose(new THREE.Vector3(x, y, z), new THREE.Quaternion(), new THREE.Vector3(s, sy || s, s));
  const G = { crownA: lumpy(1), crownB: lumpy(2),
    crownOval: (() => { const g = lumpy(3); g.scale(0.7, 1.45, 0.7); return g; })(),
    crownSpread: merge([[lumpy(4, 1), M4(0, 0.05, 0, 0.75, 0.6)], [lumpy(5, 1), M4(0.55, -0.1, 0.2, 0.55, 0.5)], [lumpy(6, 1), M4(-0.5, -0.05, -0.25, 0.6, 0.5)], [lumpy(7, 1), M4(0.05, 0.25, -0.45, 0.5, 0.45)]]),
    crownMulti: merge([[lumpy(8, 1), M4(0, 0.2, 0, 0.6)], [lumpy(9, 1), M4(0.35, -0.2, 0.25, 0.5)], [lumpy(10, 1), M4(-0.35, -0.25, -0.2, 0.5)]]), conifer: (() => { const g = new THREE.ConeGeometry(1, 1, 9, 3).translate(0, 0.5, 0), n = g.attributes.position.count, c = []; for (let i = 0; i < n; i++) { const y = g.attributes.position.getY(i), k = 0.7 + y * 0.35; c.push(k, k, k); } g.setAttribute('color', new THREE.Float32BufferAttribute(c, 3)); return g; })(), trunk: new THREE.CylinderGeometry(0.1, 0.16, 1, 6).translate(0, 0.5, 0) };

  // ----- terrain heights -----
  const dem = new Map();
  function demTile(x, y) {
    const k = x + '/' + y; if (dem.has(k)) return dem.get(k);
    const p = new Promise(res => {
      const img = new Image(); img.crossOrigin = 'anonymous';
      img.onload = () => { try { const c = canvas(256, 256), g = c.getContext('2d', { willReadFrequently: true }); g.drawImage(img, 0, 0); const d = g.getImageData(0, 0, 256, 256).data, a = new Float32Array(65536);
        for (let i = 0; i < 65536; i++) a[i] = d[i * 4] * 256 + d[i * 4 + 1] + d[i * 4 + 2] / 256 - 32768; p.v = a; } catch (e) { p.v = null; } res(); };
      img.onerror = () => { p.v = null; res(); };
      img.src = DEM_URL(DEM_Z, x, y);
    });
    dem.set(k, p); return p;
  }
  const merc = (lat, lon) => { const n = 1 << DEM_Z, s = Math.sin(lat * Math.PI / 180); return [(lon + 180) / 360 * n, (0.5 - Math.log((1 + s) / (1 - s)) / (4 * Math.PI)) * n]; };
  const fallbackH = o.fallbackHeight || (() => 0);
  function demAt(lat, lon) {
    const [fx, fy] = merc(lat, lon), tx = Math.floor(fx), ty = Math.floor(fy), t = dem.get(tx + '/' + ty);
    if (!t || !t.v) return null;
    const px = Math.min(254.999, Math.max(0, (fx - tx) * 256 - 0.5)), py = Math.min(254.999, Math.max(0, (fy - ty) * 256 - 0.5)), ix = px | 0, iy = py | 0, u = px - ix, w = py - iy, a = t.v;
    return (a[iy * 256 + ix] * (1 - u) + a[iy * 256 + ix + 1] * u) * (1 - w) + (a[(iy + 1) * 256 + ix] * (1 - u) + a[(iy + 1) * 256 + ix + 1] * u) * w;
  }
  async function ensureDem(x0, z0, x1, z1) {
    const ps = [], seen = new Set();
    for (const [x, z] of [[x0, z0], [x1, z0], [x0, z1], [x1, z1]]) { const [la, lo] = toLL(x, z), [fx, fy] = merc(la, lo), k = Math.floor(fx) + '/' + Math.floor(fy); if (!seen.has(k)) { seen.add(k); ps.push(demTile(Math.floor(fx), Math.floor(fy))); } }
    await Promise.all(ps);
  }
  const node = new Map(); let demMiss = 0;
  function nodeH(i, j) {
    const k = i * 100003 + j; let h = node.get(k);
    if (h === undefined) { const [la, lo] = toLL(i * STEP, j * STEP); h = demAt(la, lo); if (h == null) { demMiss++; return fallbackH(i * STEP, j * STEP); } node.set(k, h); }   // only cache real terrain
    return h;
  }
  function heightAt(x, z) {   // exactly matches the ground mesh triangles
    const fx = x / STEP, fz = z / STEP, i = Math.floor(fx), j = Math.floor(fz), u = fx - i, v = fz - j;
    if (u + v <= 1) { const a = nodeH(i, j); return a + (nodeH(i + 1, j) - a) * u + (nodeH(i, j + 1) - a) * v; }
    const d = nodeH(i + 1, j + 1); return d + (nodeH(i, j + 1) - d) * (1 - u) + (nodeH(i + 1, j) - d) * (1 - v);
  }

  // ----- route corridor, tiles and data chunks -----
  const routeXZ = []; for (let d = 0; d <= total; d += 20) routeXZ.push([d, ...posXZ(d)]);
  const tileKey = (i, j) => i + ',' + j, tiles = new Map(), want = new Map();   // want: key -> {i,j,chunks:Set}
  const nChunks = Math.max(1, Math.ceil(total / CHUNK));
  for (const [d, x, z] of routeXZ) {
    const ci = Math.min(nChunks - 1, Math.floor(d / CHUNK)), r = LOAD_R * 0.75;
    for (let i = Math.floor((x - r) / TILE); i <= Math.floor((x + r) / TILE); i++) for (let j = Math.floor((z - r) / TILE); j <= Math.floor((z + r) / TILE); j++) {
      const cx = (i + 0.5) * TILE, cz = (j + 0.5) * TILE; if (Math.hypot(cx - x, cz - z) > r + TILE * 0.71) continue;
      const k = tileKey(i, j); if (!want.has(k)) want.set(k, { i, j, chunks: new Set() }); want.get(k).chunks.add(ci);
    }
  }
  const feats = new Map();   // tile key -> {areas, roads, hedges, walls, trees, rows, buildings}
  const bucket = k => { let f = feats.get(k); if (!f) feats.set(k, f = { areas: [], roads: [], hedges: [], walls: [], trees: [], rows: [], buildings: [], water: [] }); return f; };
  function index(list, item, bb) {
    for (let i = Math.floor(bb[0] / TILE); i <= Math.floor(bb[2] / TILE); i++) for (let j = Math.floor(bb[1] / TILE); j <= Math.floor(bb[3] / TILE); j++) if (want.has(tileKey(i, j))) bucket(tileKey(i, j))[list].push(item);
  }
  const chunkState = new Array(nChunks).fill(0);   // 0 none, 1 loading, 2 ready, 3 fallback
  let srcNote = '';

  function overpassQuery(ci) {
    const pts = []; for (let d = ci * CHUNK - 400; d <= Math.min(total, (ci + 1) * CHUNK + 400); d += 80) { const p = o.posAt(Math.max(0, d)); pts.push(p.lat.toFixed(5) + ',' + p.lon.toFixed(5)); }
    const a = `(around:${CORRIDOR},${pts.join(',')})`;
    return `[out:json][timeout:90];(way[highway]${a};way[building]${a};way[barrier~"^(hedge|wall|retaining_wall)$"]${a};node[natural=tree]${a};way[natural~"^(tree_row|wood|scrub|water|heath|grassland)$"]${a};way[landuse]${a};way[leisure~"^(park|pitch|golf_course|garden|common)$"]${a};way[waterway~"^(river|stream|canal|drain|ditch)$"]${a};relation[natural~"^(wood|water|scrub)$"]${a};relation[landuse~"^(forest|farmland|meadow|residential)$"]${a};);out geom qt;`;
  }
  // IndexedDB cache so each route's map data is downloaded once
  const dbP = new Promise(res => { try { const r = indexedDB.open('bikeLiveCountryside', 1); r.onupgradeneeded = () => r.result.createObjectStore('osm'); r.onsuccess = () => res(r.result); r.onerror = () => res(null); } catch (e) { res(null); } });
  const dbGet = async k => { const db = await dbP; if (!db) return null; return new Promise(res => { try { const r = db.transaction('osm').objectStore('osm').get(k); r.onsuccess = () => res(r.result || null); r.onerror = () => res(null); } catch (e) { res(null); } }); };
  const dbPut = async (k, v) => { const db = await dbP; if (!db) return; try { db.transaction('osm', 'readwrite').objectStore('osm').put(v, k); } catch (e) {} };
  async function fetchChunk(ci) {
    const qy = overpassQuery(ci), key = 'v1:' + qy.length + ':' + qy.slice(60, 140) + ':' + qy.slice(-200);
    let text = await dbGet(key);
    if (!text) {
      for (const url of OVERPASS) {
        if (stopped) return null;
        try {
          const r = await fetch(url, { method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' }, body: 'data=' + encodeURIComponent(qy) });
          if (r.ok) { text = await r.text(); if (text.trim().startsWith('{')) { dbPut(key, text); break; } }
          text = null;
        } catch (e) { text = null; }
      }
    }
    if (!text) return null;
    try { return JSON.parse(text); } catch (e) { return null; }
  }
  // all roads in one grid, so the camera can keep to the left-hand lane of whatever road the GPS track follows
  const laneGrid = new Map(), LC = 30;
  function addLaneRoad(pts, w, oneway) {
    for (let i = 0; i < pts.length - 1; i++) {
      const [x0, z0] = pts[i], [x1, z1] = pts[i + 1];
      for (let a = Math.floor(Math.min(x0, x1) / LC) - 1; a <= Math.floor(Math.max(x0, x1) / LC) + 1; a++) for (let b = Math.floor(Math.min(z0, z1) / LC) - 1; b <= Math.floor(Math.max(z0, z1) / LC) + 1; b++) {
        const k = a * 100003 + b; let arr = laneGrid.get(k); if (!arr) laneGrid.set(k, arr = []); arr.push([x0, z0, x1, z1, w, oneway]);
      }
    }
  }
  function roadAt(x, z, dx, dz) {   // nearest road running roughly along (dx, dz): centre point and width
    const arr = laneGrid.get(Math.floor(x / LC) * 100003 + Math.floor(z / LC)); if (!arr) return null;
    let best = null, bd = 14;
    for (const sg of arr) { const [x0, z0, x1, z1] = sg, sx = x1 - x0, sz = z1 - z0, L = Math.hypot(sx, sz) || 1; if (Math.abs((sx * dx + sz * dz) / L) < 0.75) continue; const d = segDist(x, z, x0, z0, x1, z1); if (d < bd) { bd = d; best = sg; } }
    if (!best) return null;
    const [x0, z0, x1, z1, w] = best, sx = x1 - x0, sz = z1 - z0, L2 = sx * sx + sz * sz || 1, t = Math.max(0, Math.min(1, ((x - x0) * sx + (z - z0) * sz) / L2));
    return { x: x0 + sx * t, z: z0 + sz * t, w };
  }
  function laneOffset(x, z, dx, dz) {
    const arr = laneGrid.get(Math.floor(x / LC) * 100003 + Math.floor(z / LC)); if (!arr) return [0, 0];
    let best = null, bd = 14;
    for (const sg of arr) {
      const [x0, z0, x1, z1, w] = sg, sx = x1 - x0, sz = z1 - z0, L = Math.hypot(sx, sz) || 1;
      if (Math.abs((sx * dx + sz * dz) / L) < 0.75) continue;          // must run the same way as the ride
      const d = segDist(x, z, x0, z0, x1, z1); if (d < bd) { bd = d; best = sg; }
    }
    if (!best) return [0, 0];
    const [x0, z0, x1, z1, w, oneway] = best, sx = x1 - x0, sz = z1 - z0, L2 = sx * sx + sz * sz || 1;
    const t = Math.max(0, Math.min(1, ((x - x0) * sx + (z - z0) * sz) / L2)), px = x0 + sx * t, pz = z0 + sz * t;
    const lat = oneway ? w * 0.22 : w >= 5 ? w * 0.25 : w * 0.12;     // UK: keep left
    return [px + dz * lat - x, pz - dx * lat - z];
  }
  function ingest(data) {
    const seen = ingest.seen || (ingest.seen = new Set());
    for (const e of data.elements || []) {
      const id = (e.type === 'node' ? 1 : e.type === 'way' ? 2 : 3) * 1e10 + e.id; if (seen.has(id)) continue; seen.add(id);
      const t = e.tags || {};
      if (e.type === 'node') { if (t.natural === 'tree') { const [x, z] = toXZ(e.lat, e.lon); index('trees', [x, z, idHash(e.id)], [x, z, x, z]); } continue; }
      let rings = [];
      if (e.type === 'way' && e.geometry) rings = [e.geometry.map(g => toXZ(g.lat, g.lon))];
      else if (e.type === 'relation' && e.members) rings = e.members.filter(m => m.geometry && (m.role === 'outer' || m.role === 'inner')).map(m => m.geometry.map(g => toXZ(g.lat, g.lon)));
      if (!rings.length || rings[0].length < 2) continue;
      const pts = rings[0], bb = bboxOf(rings.flat());
      if (t.highway && !t.area && t.tunnel !== 'yes' && t.highway !== 'construction' && t.highway !== 'proposed') {
        if (ROADW[t.highway] || PATHS.has(t.highway)) addLaneRoad(pts, ROADW[t.highway] ? (+t.width > 1 && +t.width < 15 ? +t.width : ROADW[t.highway]) : 1.6, t.oneway === 'yes' || t.junction === 'roundabout');
        if (ROADW[t.highway]) index('roads', { pts, w: +t.width > 1 && +t.width < 15 ? +t.width : ROADW[t.highway], kind: t.highway === 'track' ? 'track' : MAJOR.has(t.highway) ? 'major' : 'lane', bb }, bb);
        else if (PATHS.has(t.highway)) index('roads', { pts, w: 1.6, kind: 'path', bb }, bb);
        continue;
      }
      if (t.building && e.type === 'way') { if (pts.length >= 4) index('buildings', { pts: pts.slice(0, -1), t, id: e.id, bb }, bb); continue; }
      if (t.barrier === 'hedge') { index('hedges', { pts, id: e.id, bb }, bb); continue; }
      if (t.barrier === 'wall' || t.barrier === 'retaining_wall') { index('walls', { pts, bb }, bb); continue; }
      if (t.natural === 'tree_row') { index('rows', { pts, id: e.id, bb }, bb); continue; }
      if (t.waterway) { index('water', { pts, w: t.waterway === 'river' ? 12 : t.waterway === 'canal' ? 9 : t.waterway === 'stream' ? 2.2 : 1.3, bb }, bb); continue; }
      const st = areaStyle(t, e.id); if (st && (e.type === 'relation' || pts.length >= 4)) index('areas', { rings, st, id: e.id, bb }, bb);
    }
  }
  // no map data (Overpass busy / offline): hedges either side of the route and some trees, so it still feels like a lane
  function fallbackChunk(ci) {
    const r = rng(ci + 1);
    for (const side of [1, -1]) {
      let run = [];
      const flush = () => { if (run.length > 3) { const bb = bboxOf(run); index('hedges', { pts: run, id: ci * 1000 + side, bb, synthetic: true }, bb); } run = []; };
      for (let d = ci * CHUNK; d <= Math.min(total, (ci + 1) * CHUNK); d += 6) {
        const [x0, z0] = posXZ(d - 3), [x1, z1] = posXZ(d + 3), L = Math.hypot(x1 - x0, z1 - z0) || 1, nx = -(z1 - z0) / L, nz = (x1 - x0) / L, [x, z] = posXZ(d);
        if (r() < 0.015) flush(); else run.push([x + nx * 5.5 * side, z + nz * 5.5 * side]);
      }
      flush();
    }
    for (let d = ci * CHUNK; d <= Math.min(total, (ci + 1) * CHUNK); d += 30) {
      const [x, z] = posXZ(d), a = r() * 6.28, rr = 9 + r() * 120; const tx = x + Math.cos(a) * rr, tz = z + Math.sin(a) * rr; index('trees', [tx, tz, r()], [tx, tz, tx, tz]);
    }
    let lane = routeXZ.filter(p => p[0] >= ci * CHUNK - 40 && p[0] <= (ci + 1) * CHUNK + 40).map(p => [p[1], p[2]]);
    for (let pass = 0; pass < 3; pass++) lane = lane.map((p, k) => k === 0 || k === lane.length - 1 ? p : [(lane[k - 1][0] + p[0] * 2 + lane[k + 1][0]) / 4, (lane[k - 1][1] + p[1] * 2 + lane[k + 1][1]) / 4]);
    if (lane.length > 1) { const bb = bboxOf(lane); index('roads', { pts: lane, w: 4.6, kind: 'lane', bb }, bb); }
  }
  async function loadChunk(ci) {
    if (chunkState[ci]) return; chunkState[ci] = 1;
    const data = await fetchChunk(ci); if (stopped) return;
    if (data && (data.elements || []).length) { ingest(data); chunkState[ci] = 2; }
    else { fallbackChunk(ci); chunkState[ci] = 3; srcNote = ' Map data server busy: showing generic hedgerows for part of the route.'; }
  }

  // ----- building one tile -----
  function mkGeo(pos, uv, col, idx, norm) {
    const g = new THREE.BufferGeometry();
    g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3));
    if (uv) g.setAttribute('uv', new THREE.Float32BufferAttribute(uv, 2));
    if (col) g.setAttribute('color', new THREE.Float32BufferAttribute(col, 3));
    if (idx) g.setIndex(idx);
    if (norm) g.setAttribute('normal', new THREE.Float32BufferAttribute(norm, 3)); else g.computeVertexNormals();
    g.computeBoundingSphere(); return g;
  }
  function makeRoadIndex(f) {   // grid of road segments for clearance checks
    const cell = 25, grid = new Map(), add = (x0, z0, x1, z1, hw) => {
      for (let i = Math.floor((Math.min(x0, x1) - hw) / cell); i <= Math.floor((Math.max(x0, x1) + hw) / cell); i++) for (let j = Math.floor((Math.min(z0, z1) - hw) / cell); j <= Math.floor((Math.max(z0, z1) + hw) / cell); j++) { const k = i * 100003 + j; let a = grid.get(k); if (!a) grid.set(k, a = []); a.push([x0, z0, x1, z1, hw]); }
    };
    for (const r of f.roads) for (let i = 0; i < r.pts.length - 1; i++) add(r.pts[i][0], r.pts[i][1], r.pts[i + 1][0], r.pts[i + 1][1], r.w / 2);
    for (let i = 0; i < routeXZ.length - 1; i++) add(routeXZ[i][1], routeXZ[i][2], routeXZ[i + 1][1], routeXZ[i + 1][2], 3.5);
    for (const wv of f.water) for (let i = 0; i < wv.pts.length - 1; i++) add(wv.pts[i][0], wv.pts[i][1], wv.pts[i + 1][0], wv.pts[i + 1][1], wv.w / 2 + 2);
    return (x, z, margin) => { const a = grid.get(Math.floor(x / cell) * 100003 + Math.floor(z / cell)); if (!a) return true; for (const s of a) if (segDist(x, z, s[0], s[1], s[2], s[3]) < s[4] + margin) return false; return true; };
  }
  async function buildTile(w) {
    const { i, j } = w, x0 = i * TILE, z0 = j * TILE, x1 = x0 + TILE, z1 = z0 + TILE, key = tileKey(i, j);
    const f = feats.get(key) || bucket(key), grp = new THREE.Group(), disp = [];
    await ensureDem(x0 - STEP, z0 - STEP, x1 + STEP, z1 + STEP); if (stopped) return;
    const clear = makeRoadIndex(f), inTile = (x, z) => x >= x0 && x < x1 && z >= z0 && z < z1;
    const bld = f.buildings.map(b => ({ ...b, ring: b.pts }));
    const inBuilding = (x, z) => { for (const b of bld) if (x > b.bb[0] - 1 && x < b.bb[2] + 1 && z > b.bb[1] - 1 && z < b.bb[3] + 1 && pip(x, z, [b.ring])) return true; return false; };

    // ground: mesh following the terrain, painted with fields, woods, roads and water
    const treesOut = [];
    const N = TILE / STEP, pos = [], nor = [], uv = [], idx = [];
    for (let b = 0; b <= N; b++) for (let a = 0; a <= N; a++) {
      const gi = i * N + a, gj = j * N + b, h = nodeH(gi, gj);
      pos.push(gi * STEP, h, gj * STEP); uv.push(a / N, 1 - b / N);
      const nx = (nodeH(gi - 1, gj) - nodeH(gi + 1, gj)) / (2 * STEP), nz = (nodeH(gi, gj - 1) - nodeH(gi, gj + 1)) / (2 * STEP), l = Math.hypot(nx, 1, nz);
      nor.push(nx / l, 1 / l, nz / l);
    }
    for (let b = 0; b < N; b++) for (let a = 0; a < N; a++) { const p = b * (N + 1) + a, q2 = p + 1, r = p + N + 1, s = r + 1; idx.push(p, r, q2, q2, r, s); }
    const cv = canvas(TEX, TEX), g = cv.getContext('2d'), S = TEX / TILE;
    const P = ([x, z]) => [(x - x0) * S, (z - z0) * S];
    g.fillStyle = '#7d9f4e'; g.fillRect(0, 0, TEX, TEX);
    const path = rings => { g.beginPath(); for (const r of rings) r.forEach((p, k) => { const [px, py] = P(p); k ? g.lineTo(px, py) : g.moveTo(px, py); }); };
    for (const a of [...f.areas].sort((p, q2) => p.st.z - q2.st.z)) {
      path(a.rings); g.fillStyle = a.st.c; g.fill('evenodd');
      if (a.st.stripes) {
        g.save(); path(a.rings); g.clip('evenodd');
        const r = idHash(a.id), ang = r * Math.PI, cx = TEX / 2, cy = TEX / 2, D = TEX * 1.5;
        g.translate(cx, cy); g.rotate(ang);
        for (let y = -D; y < D; y += 3 * S) { g.fillStyle = (Math.round(y / (3 * S)) % 2) ? 'rgba(255,255,230,0.07)' : 'rgba(0,0,0,0.06)'; g.fillRect(-D, y, 2 * D, 1.5 * S); }
        for (let y = -D + r * 24 * S; y < D; y += 24 * S) { g.fillStyle = 'rgba(70,60,40,0.22)'; g.fillRect(-D, y, 2 * D, 0.6 * S); g.fillRect(-D, y + 1.9 * S, 2 * D, 0.6 * S); }
        g.restore();
      }
    }
    g.lineCap = 'round'; g.lineJoin = 'round';
    for (const pass of [0, 1]) for (const r of f.roads) {   // verge then surface (so distant roads still show)
      g.strokeStyle = pass ? (r.kind === 'track' || r.kind === 'path' ? '#a8987a' : '#6f6d68') : 'rgba(80,95,55,0.5)';
      g.lineWidth = (r.w + (pass ? 0 : 2.5)) * S; g.beginPath(); r.pts.forEach((p, k) => { const [px, py] = P(p); k ? g.lineTo(px, py) : g.moveTo(px, py); }); g.stroke();
    }
    g.globalCompositeOperation = 'multiply'; g.drawImage(T.mottle, 0, 0, TEX, TEX);
    // muddy bank edge, then cut the channel out of the ground so the stream sits below it
    g.globalCompositeOperation = 'source-over';
    for (const wv of f.water) { g.strokeStyle = '#6b6243'; g.lineWidth = (wv.w + 3.8) * S; g.beginPath(); wv.pts.forEach((p, k) => { const [px, py] = P(p); k ? g.lineTo(px, py) : g.moveTo(px, py); }); g.stroke(); }
    g.globalCompositeOperation = 'destination-out';
    for (const wv of f.water) { g.strokeStyle = '#000'; g.lineWidth = (wv.w + 2.2) * S; g.beginPath(); wv.pts.forEach((p, k) => { const [px, py] = P(p); k ? g.lineTo(px, py) : g.moveTo(px, py); }); g.stroke(); }
    g.globalCompositeOperation = 'source-over';
    const gtex = tex(cv, false); gtex.anisotropy = 8;
    const gmat = withDetail(new THREE.MeshLambertMaterial({ map: gtex, alphaTest: f.water.length ? 0.5 : 0 }), T.detail, 0.32);
    const ground = new THREE.Mesh(mkGeo(pos, uv, null, idx, nor), gmat); ground.receiveShadow = true; grp.add(ground); disp.push(ground.geometry, gmat, gtex);
    await idle(); if (stopped) return;

    // streams and rivers: earth channel with banks, water surface below ground level
    const cp = [], ci2 = [], cc = [], wp2 = [], wi2 = [];
    for (const wv of f.water) {
      const pts = densify(wv.pts, 3), hw = wv.w / 2, depth = Math.min(1.6, 0.5 + wv.w * 0.12), cb = cp.length / 3, wb2 = wp2.length / 3; let n = 0;
      for (let k = 0; k < pts.length; k++) {
        const [x, z] = pts[k], a = pts[Math.max(0, k - 1)], b = pts[Math.min(pts.length - 1, k + 1)], L = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, nx = -(b[1] - a[1]) / L, nz = (b[0] - a[0]) / L;
        const top = hw + 1.9, bed = hw * 0.8, offs = [top, hw + 0.4, bed, -bed, -hw - 0.4, -top];
        const gl = Math.min(heightAt(x + nx * top, z + nz * top), heightAt(x - nx * top, z - nz * top), heightAt(x, z)), ys = [null, gl - depth * 0.55, gl - depth, gl - depth, gl - depth * 0.55, null];
        offs.forEach((o2, m) => { const px = x + nx * o2, pz = z + nz * o2, y = ys[m] == null ? heightAt(px, pz) + 0.03 : ys[m]; cp.push(px, y, pz); if (m === 0 || m === 5) cc.push(0.12, 0.17, 0.045); else if (m === 1 || m === 4) cc.push(0.1, 0.09, 0.04); else cc.push(0.045, 0.04, 0.025); });
        wp2.push(x + nx * (hw + 0.2), gl - depth * 0.62, z + nz * (hw + 0.2), x - nx * (hw + 0.2), gl - depth * 0.62, z - nz * (hw + 0.2));
        if (k) { for (let m = 0; m < 5; m++) { const p = cb + (n - 1) * 6 + m, q4 = p + 6; ci2.push(p, q4, p + 1, p + 1, q4, q4 + 1); } const p = wb2 + (n - 1) * 2; wi2.push(p, p + 2, p + 1, p + 1, p + 2, p + 3); }
        n++;
        if (hash2(Math.round(x), Math.round(z)) < 0.12) { const sd = hash2(z, x) < 0.5 ? 1 : -1; treesOut.push([x + nx * sd * (top + 0.6), z + nz * sd * (top + 0.6), hash2(x * 3, z), 'bank']); }
      }
    }
    if (ci2.length) { const m = new THREE.Mesh(mkGeo(cp, null, cc, ci2), M.bank); m.receiveShadow = true; grp.add(m); disp.push(m.geometry); const wm = new THREE.Mesh(mkGeo(wp2, null, null, wi2), M.water); grp.add(wm); disp.push(wm.geometry); }

    // road surfaces
    const rd = { lane: [[], [], []], major: [[], [], []], track: [[], [], []] };
    for (const r of f.roads) {
      if (r.kind === 'path') continue;
      const pts = densify(r.pts, 5), B = rd[r.kind], base = B[0].length / 3, hw = r.w / 2; let v = 0;
      for (let k = 0; k < pts.length; k++) {
        const [x, z] = pts[k], a = pts[Math.max(0, k - 1)], b = pts[Math.min(pts.length - 1, k + 1)], L = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, nx = -(b[1] - a[1]) / L, nz = (b[0] - a[0]) / L;
        if (k) v += Math.hypot(x - pts[k - 1][0], z - pts[k - 1][1]);
        const lx = x + nx * hw, lz = z + nz * hw, rx = x - nx * hw, rz = z - nz * hw, hc = heightAt(x, z);
        B[0].push(lx, Math.max(heightAt(lx, lz), hc - 0.3) + 0.12, lz, rx, Math.max(heightAt(rx, rz), hc - 0.3) + 0.12, rz);
        B[1].push(0, v / 8, 1, v / 8);
        if (k) { const p = base + (k - 1) * 2; B[2].push(p, p + 2, p + 1, p + 1, p + 2, p + 3); }
      }
    }
    for (const kind in rd) if (rd[kind][2].length) { const m = new THREE.Mesh(mkGeo(rd[kind][0], rd[kind][1], null, rd[kind][2]), M[kind]); m.receiveShadow = true; grp.add(m); disp.push(m.geometry); }
    await idle(); if (stopped) return;

    // hedges (OSM hedges + field boundaries) and stone walls
    const hp = [], hu = [], hc = [], hi = [], occupied = new Set();
    const addHedge = (src, id, synthetic) => {
      const pts = densify(src, 2.5), r = rng(id % 2147483647 + 7), baseH = 1.4 + r() * 0.8, wide = 0.8 + r() * 0.35;
      let run = [], taperStart = true;
      const flush = (taperEnd) => {
        if (run.length < 2) { run = []; return; }
        const base = hp.length / 3, last = run.length - 1; let v = 0;
        for (let k = 0; k < run.length; k++) {
          const [x, z] = run[k], a = run[Math.max(0, k - 1)], b = run[Math.min(last, k + 1)], L = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, nx = -(b[1] - a[1]) / L, nz = (b[0] - a[0]) / L;
          if (k) v += Math.hypot(x - run[k - 1][0], z - run[k - 1][1]);
          const end = (k === 0 && taperStart) || (k === last && taperEnd), shrink = end ? 0.55 : 1;
          const y = heightAt(x, z), h = (baseH + (hash2(x * 3, z * 3) - 0.5) * 0.5 + Math.sin(v * 0.9 + id) * 0.18) * (end ? 0.7 : 1), wb = (wide + hash2(z * 5, x * 5) * 0.3) * shrink, wt = wb * 0.65;
          hp.push(x + nx * wb, y - 0.2, z + nz * wb, x + nx * wt, y + h, z + nz * wt, x - nx * wt, y + h, z - nz * wt, x - nx * wb, y - 0.2, z - nz * wb);
          hu.push(v / 2, 0, v / 2, h / 2, v / 2, h / 2 + wt, v / 2, h + wt * 2);
          const s = 1.05 + hash2(x, z) * 0.35; hc.push(s * 0.8, s * 0.8, s * 0.75, s, s, s * 0.95, s, s, s * 0.95, s * 0.8, s * 0.8, s * 0.75);
          if (k) { const p = base + (k - 1) * 4, n = p + 4; hi.push(p, n, p + 1, p + 1, n, n + 1, p + 1, n + 1, p + 2, p + 2, n + 1, n + 2, p + 2, n + 2, p + 3, p + 3, n + 2, n + 3); }
          { const tr = hash2(Math.round(x / 2), Math.round(z / 2)), grp2 = hash2(Math.round(x / 60), Math.round(z / 60));
            if (tr < 0.02 + grp2 * 0.06) treesOut.push([x, z, tr * 20, 'hedge']);
            else if (tr > 0.86) treesOut.push([x + nx * 0.2, z + nz * 0.2, tr, 'bush']); }
        }
        // end caps, so a hedge never shows its hollow inside
        const f0 = base, fl = base + last * 4; hi.push(f0, f0 + 1, f0 + 2, f0, f0 + 2, f0 + 3, fl, fl + 2, fl + 1, fl, fl + 3, fl + 2);
        run = [];
      };
      const key = (x, z) => Math.round(x / 2) * 100003 + Math.round(z / 2);
      for (let k = 0; k < pts.length; k++) {
        const [x, z] = pts[k], inT = inTile(x, z), ok = clear(x, z, 1.3) && !occupied.has(key(x, z));
        if (inT && ok) {
          if (!run.length) {   // entering this tile mid-hedge: start from the point outside so neighbouring tiles join up
            const pr = pts[k - 1]; taperStart = true;
            if (pr && !inTile(pr[0], pr[1]) && clear(pr[0], pr[1], 1.3)) { run.push(pr); taperStart = false; }
          }
          occupied.add(key(x, z)); run.push([x, z]);
        } else if (run.length && !inT && clear(x, z, 1.3)) { run.push([x, z]); flush(false); }   // leaving the tile: overlap, no taper
        else flush(true);
      }
      flush(true);
    };
    let nY = 0; const breathe = async every => { if (++nY % every === 0) { await idle(); return stopped; } return false; };
    for (const h of f.hedges) { addHedge(h.pts, h.id, h.synthetic); if (await breathe(25)) return; }
    for (const a of f.areas) if (a.st.hedge) { for (const ring of a.rings) addHedge(ring, a.id, false); if (await breathe(25)) return; }
    if (hi.length) { const m = new THREE.Mesh(mkGeo(hp, hu, hc, hi), M.hedge); m.castShadow = m.receiveShadow = true; grp.add(m); disp.push(m.geometry); }
    const wp = [], wu = [], wi = [];
    for (const wl of f.walls) {
      const pts = densify(wl.pts, 3); let base = wp.length / 3, v = 0, open = false;
      for (let k = 0; k < pts.length; k++) {
        const [x, z] = pts[k], a = pts[Math.max(0, k - 1)], b = pts[Math.min(pts.length - 1, k + 1)], L = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, nx = -(b[1] - a[1]) / L * 0.28, nz = (b[0] - a[0]) / L * 0.28;
        if (!inTile(x, z) || !clear(x, z, 0.6)) { open = false; continue; }
        if (k) v += Math.hypot(x - pts[k - 1][0], z - pts[k - 1][1]);
        const y = heightAt(x, z), p = wp.length / 3;
        wp.push(x + nx, y - 0.2, z + nz, x + nx, y + 1.2, z + nz, x - nx, y + 1.2, z - nz, x - nx, y - 0.2, z - nz); wu.push(v / 2.5, 0, v / 2.5, 0.6, v / 2.5, 0.7, v / 2.5, 0);
        if (open) { const s = p - 4; wi.push(s, p, s + 1, s + 1, p, p + 1, s + 1, p + 1, s + 2, s + 2, p + 1, p + 2, s + 2, p + 2, s + 3, s + 3, p + 2, p + 3); }
        open = true;
      }
    }
    if (wi.length) { const m = new THREE.Mesh(mkGeo(wp, wu, null, wi), M.wall); m.castShadow = m.receiveShadow = true; grp.add(m); disp.push(m.geometry); }
    await idle(); if (stopped) return;

    // buildings: walls with windows, gable or hipped roofs
    const bp = [], bu = [], bc = [], pp = [], pu = [], pc = [], rp = [], ru = [], rc = [];
    const WALLS = ['#a0604a', '#a96c50', '#94583f', '#c4a57c', '#e8e0cc', '#efece4', '#b8ad96', '#9b6650'], ROOFS = ['#7b4030', '#6a3a2c', '#4b5058', '#58402f', '#86503a', '#3f4349'];
    for (const b of bld) {
      if (await breathe(60)) return;
      let ring = b.ring; const cx = ring.reduce((s, p) => s + p[0], 0) / ring.length, cz = ring.reduce((s, p) => s + p[1], 0) / ring.length;
      if (!inTile(cx, cz)) continue;
      let area = 0; for (let k = 0; k < ring.length; k++) { const [ax, az] = ring[k], [bx, bz] = ring[(k + 1) % ring.length]; area += ax * bz - bx * az; }
      if (area > 0) ring = [...ring].reverse();   // clockwise in x/z so wall faces point outwards area = Math.abs(area) / 2; if (area < 6) continue;
      const t = b.t, r = rng(b.id % 2147483647 + 1), kind = t.building;
      const small = ['garage', 'garages', 'shed', 'hut', 'carport', 'greenhouse', 'roof', 'kiosk'].includes(kind), farm = ['barn', 'farm_auxiliary', 'stable', 'cowshed', 'agricultural'].includes(kind);
      let h = +String(t.height || '').replace(/[^\d.]/g, '') || (+t['building:levels'] ? +t['building:levels'] * 2.8 + 0.6 : 0);
      if (!h) h = small ? 2.6 : farm ? 6.5 : kind === 'church' ? 11 : ['commercial', 'industrial', 'warehouse', 'retail', 'school'].includes(kind) ? 7.5 : kind === 'apartments' ? 11 : area > 400 ? 8 : 5.6;
      let base = Infinity; for (const [x, z] of ring) base = Math.min(base, heightAt(x, z)); base -= 0.3;
      const top = base + h + 0.3, wc = new THREE.Color(farm ? (r() < 0.5 ? '#6f6a5e' : '#8a5a42') : WALLS[Math.floor(r() * WALLS.length)]), plain = small || farm;
      const P2 = plain ? [pp, pu, pc] : [bp, bu, bc]; let u = 0;
      for (let k = 0; k < ring.length; k++) {
        const [ax, az] = ring[k], [bx, bz] = ring[(k + 1) % ring.length], L = Math.hypot(bx - ax, bz - az), s = 0.92 + r() * 0.12;
        P2[0].push(ax, base, az, bx, base, bz, bx, top, bz, ax, base, az, bx, top, bz, ax, top, az);
        const u1 = u + L / 3, v1 = (top - base) / 3; P2[1].push(u, 0, u1, 0, u1, v1, u, 0, u1, v1, u, v1); u = Math.round(u1 + 0.5);
        for (let c = 0; c < 6; c++) P2[2].push(wc.r * s, wc.g * s, wc.b * s);
      }
      // roof
      const rcol = new THREE.Color(farm ? '#5e6266' : ROOFS[Math.floor(r() * ROOFS.length)]), push3 = (a, b2, c2, ua, ub, uc, col) => { rp.push(...a, ...b2, ...c2); ru.push(...ua, ...ub, ...uc); for (let c = 0; c < 3; c++) rc.push(col.r, col.g, col.b); };
      let rect = ring.length === 4;
      if (rect) for (let k = 0; k < 4; k++) { const a = ring[k], b2 = ring[(k + 1) % 4], c2 = ring[(k + 2) % 4], d1 = [b2[0] - a[0], b2[1] - a[1]], d2 = [c2[0] - b2[0], c2[1] - b2[1]]; const cos = (d1[0] * d2[0] + d1[1] * d2[1]) / (Math.hypot(...d1) * Math.hypot(...d2) || 1); if (Math.abs(cos) > 0.26) rect = false; }
      if (rect && kind !== 'flat') {
        // gable: ridge along the long side
        let [A, B, C, D] = ring; if (Math.hypot(B[0] - A[0], B[1] - A[1]) < Math.hypot(C[0] - B[0], C[1] - B[1])) [A, B, C, D] = [B, C, D, A];
        const width = Math.hypot(C[0] - B[0], C[1] - B[1]), rh = Math.min(4.2, width * (small ? 0.25 : 0.42)), o2 = 0.3;
        const mid = (p, q3) => [(p[0] + q3[0]) / 2, (p[1] + q3[1]) / 2], ex = (p, from, k2) => { const dx = p[0] - from[0], dz = p[1] - from[1], L = Math.hypot(dx, dz) || 1; return [p[0] + dx / L * k2, p[1] + dz / L * k2]; };
        const m1 = mid(A, D), m2 = mid(B, C), cen = [cx, cz];
        const Ao = ex(A, cen, o2), Bo = ex(B, cen, o2), Co = ex(C, cen, o2), Do = ex(D, cen, o2), m1o = ex(m1, m2, o2), m2o = ex(m2, m1, o2);
        const E = top - 0.15, R = top + rh, sl = Math.hypot(width / 2, rh) / 2.2, len = Math.hypot(B[0] - A[0], B[1] - A[1]) / 2.2;
        const v3 = (p, y) => [p[0], y, p[1]];
        push3(v3(Ao, E), v3(Bo, E), v3(m2o, R), [0, 0], [len, 0], [len, sl], rcol); push3(v3(Ao, E), v3(m2o, R), v3(m1o, R), [0, 0], [len, sl], [0, sl], rcol);
        push3(v3(Co, E), v3(Do, E), v3(m1o, R), [0, 0], [len, 0], [len, sl], rcol); push3(v3(Co, E), v3(m1o, R), v3(m2o, R), [0, 0], [len, sl], [0, sl], rcol);
        const gc = wc.clone().multiplyScalar(0.95);
        push3(v3(A, top), v3(m1, R), v3(D, top), [0, 0], [0.1, 0.1], [0.2, 0], gc); push3(v3(B, top), v3(C, top), v3(m2, R), [0, 0], [0.2, 0], [0.1, 0.1], gc);
      } else {
        let convex = ring.length <= 10; for (let k = 0; k < ring.length && convex; k++) { const a = ring[k], b2 = ring[(k + 1) % ring.length], c2 = ring[(k + 2) % ring.length]; if ((b2[0] - a[0]) * (c2[1] - b2[1]) - (b2[1] - a[1]) * (c2[0] - b2[0]) < 0) convex = false; }
        if (convex && !['commercial', 'industrial', 'warehouse', 'retail', 'apartments'].includes(kind)) {
          const rh = Math.min(3.5, Math.sqrt(area) * 0.3), apex = [cx, top + rh, cz];
          for (let k = 0; k < ring.length; k++) { const a = ring[k], b2 = ring[(k + 1) % ring.length], L = Math.hypot(b2[0] - a[0], b2[1] - a[1]) / 2.2; push3([a[0], top, a[1]], [b2[0], top, b2[1]], apex, [0, 0], [L, 0], [L / 2, 2], rcol); }
        } else {
          const tri = THREE.ShapeUtils.triangulateShape(ring.map(p => new THREE.Vector2(p[0], p[1])), []), fc = new THREE.Color('#55575a');
          for (const [a, b2, c2] of tri) push3([ring[a][0], top, ring[a][1]], [ring[c2][0], top, ring[c2][1]], [ring[b2][0], top, ring[b2][1]], [ring[a][0] / 3, ring[a][1] / 3], [ring[c2][0] / 3, ring[c2][1] / 3], [ring[b2][0] / 3, ring[b2][1] / 3], fc);
        }
      }
      if (f.areas.some(a => a.st.gardens && pip(cx, cz, a.rings)) || r() < 0.3) for (let k = 0; k < 2; k++) if (r() < 0.55) { const a = r() * 6.28, d = Math.sqrt(area) * 0.7 + 4 + r() * 8; treesOut.push([cx + Math.cos(a) * d, cz + Math.sin(a) * d, r(), 'garden']); }
    }
    for (const [P3, U3, C3, mat] of [[bp, bu, bc, M.house], [pp, pu, pc, M.plain], [rp, ru, rc, M.roof]]) if (P3.length) { const m = new THREE.Mesh(mkGeo(P3, U3, C3, null), mat); m.castShadow = m.receiveShadow = true; grp.add(m); disp.push(m.geometry); }
    await idle(); if (stopped) return;

    // trees: OSM trees and rows, woods, scrub, orchards, hedgerow and garden trees
    for (const t of f.trees) treesOut.push([t[0], t[1], t[2], 'osm']);
    for (const rw of f.rows) for (const [x, z] of densify(rw.pts, 8)) treesOut.push([x, z, hash2(x, z), 'row']);
    for (const a of f.areas) {
      const st = a.st; if (!st.wood && !st.scrub && !st.orchard) continue;
      const sp = st.wood ? 6.5 : 6, bx0 = Math.max(a.bb[0], x0), bz0 = Math.max(a.bb[1], z0), bx1 = Math.min(a.bb[2], x1), bz1 = Math.min(a.bb[3], z1);
      for (let x = Math.ceil(bx0 / sp) * sp; x < bx1; x += sp) for (let z = Math.ceil(bz0 / sp) * sp; z < bz1; z += sp) {
        const h1 = hash2(x * 1.3, z * 1.7), h2 = hash2(z * 2.1, x * 0.7); if (st.scrub && h1 < 0.4) continue;
        const tx = x + (st.orchard ? 0 : (h1 - 0.5) * sp * 0.9), tz = z + (st.orchard ? 0 : (h2 - 0.5) * sp * 0.9);
        if (pip(tx, tz, a.rings)) treesOut.push([tx, tz, h1, st.wood ? 'wood' : st.scrub ? 'scrub' : 'orchard']);
      }
    }
    const crowns = [[], [], [], [], [], []], trunks = [], col = new THREE.Color(), mtx = new THREE.Matrix4(), qn = new THREE.Quaternion(), sc = new THREE.Vector3(), ps = new THREE.Vector3(), up = new THREE.Vector3(0, 1, 0);
    let count = 0;
    for (const [x, z, r0, kind] of treesOut) {
      if (await breathe(400)) return;
      if (!inTile(x, z) || count > 4500) continue;
      const r = rng(Math.floor(r0 * 1e9) + 1);
      const pick = r();
      let crownR, trunkH, type = pick < 0.25 ? 0 : pick < 0.45 ? 1 : pick < 0.72 ? 4 : pick < 0.88 ? 5 : 3;
      if (kind === 'scrub' || kind === 'bank' || kind === 'bush') { crownR = kind === 'bush' ? 1.1 + r() * 0.9 : 1 + r() * 1.2; trunkH = 0; type = r() < 0.5 ? 0 : 5; }
      else if (kind === 'orchard') { crownR = 1.8 + r() * 0.8; trunkH = 1.3; }
      else if (kind === 'garden' || (kind === 'hedge' && r() < 0.55)) { crownR = 2 + r() * 2.2; trunkH = 1 + r() * 1.5; if (kind === 'garden' && r() < 0.25) type = 2; }
      else if (kind === 'wood' && r() < 0.3) { crownR = 1.5 + r() * 1.5; trunkH = 0.3; }   // undergrowth
      else { crownR = 3 + r() * 4; trunkH = 1.2 + r() * 1.8; if (kind === 'wood' && r() < 0.15) type = 2; if (type === 4) { crownR *= 1.35; trunkH *= 0.8; } }
      if (!clear(x, z, kind === 'bush' ? 0.3 : type === 2 ? 1.5 : crownR * 0.55 + 0.5)) continue;
      if (kind !== 'wood' && kind !== 'scrub' && inBuilding(x, z)) continue;
      const y = heightAt(x, z) + (kind === 'bush' ? 1.3 : 0); count++;
      const hue = 0.2 + r() * 0.1, light = kind === 'scrub' || kind === 'bush' ? 0.15 + r() * 0.06 : 0.16 + r() * 0.13;
      col.setHSL(type === 2 ? 0.33 + r() * 0.05 : hue, 0.35 + r() * 0.25, type === 2 ? 0.14 + r() * 0.05 : light);
      qn.setFromAxisAngle(up, r() * 6.28);
      if (type === 2) { const H = 9 + r() * 9; ps.set(x, y + trunkH * 0.6, z); sc.set(crownR * 0.9, H, crownR * 0.9); }
      else { ps.set(x, y + trunkH + crownR * (type === 3 ? 1.2 : type === 4 ? 0.45 : 0.75), z); sc.set(crownR * (0.9 + r() * 0.25), crownR * (0.85 + r() * 0.3), crownR * (0.9 + r() * 0.25)); }
      mtx.compose(ps, qn, sc); crowns[type].push(mtx.clone(), col.clone());
      if (trunkH > 0.3) { ps.set(x, y - 0.2, z); const tw = type === 2 ? crownR * 0.5 : crownR * 0.42; sc.set(tw, trunkH + (type === 2 ? 1 : crownR * 0.6), tw); mtx.compose(ps, qn, sc); trunks.push(mtx.clone()); }
    }
    const geos = [G.crownA, G.crownB, G.conifer, G.crownOval, G.crownSpread, G.crownMulti];
    crowns.forEach((arr, t) => {
      if (!arr.length) return; const n = arr.length / 2, im = new THREE.InstancedMesh(geos[t], M.crown, n);
      for (let k = 0; k < n; k++) { im.setMatrixAt(k, arr[k * 2]); im.setColorAt(k, arr[k * 2 + 1]); }
      im.instanceMatrix.needsUpdate = true; im.instanceColor.needsUpdate = true; im.castShadow = im.receiveShadow = true; im.computeBoundingSphere(); grp.add(im); disp.push(im);
    });
    if (trunks.length) { const im = new THREE.InstancedMesh(G.trunk, M.trunk, trunks.length); trunks.forEach((m, k) => im.setMatrixAt(k, m)); im.instanceMatrix.needsUpdate = true; im.castShadow = true; im.computeBoundingSphere(); grp.add(im); disp.push(im); }

    if (stopped) { disp.forEach(d => d.dispose && d.dispose()); return; }
    scene.add(grp); tiles.set(key, { grp, disp });
  }
  function dropTile(key) { const t = tiles.get(key); if (!t) return; scene.remove(t.grp); t.disp.forEach(d => d.dispose && d.dispose()); tiles.delete(key); }

  // ----- streaming loop: data chunks and tiles near the rider -----
  let camD = o.getD(), busy = false, firstReady = false;
  async function stream() {
    if (busy || stopped) return; busy = true;
    try {
      const [rx, rz] = posXZ(camD);
      const near = [...want.values()].map(w => [Math.hypot((w.i + 0.5) * TILE - rx, (w.j + 0.5) * TILE - rz), w]).filter(([d]) => d < LOAD_R).sort((a, b) => a[0] - b[0]);
      // map data needed by nearby tiles (a loop route can need the last part at the start), plus the next part ahead
      const need = []; for (const [, w] of near) for (const c of w.chunks) if (!need.includes(c)) need.push(c);
      const ahead = Math.min(nChunks - 1, Math.floor((camD + LOAD_R + 600) / CHUNK)); if (!need.includes(ahead)) need.push(ahead);
      for (const ci of need) if (!chunkState[ci]) {
        msg(firstReady ? '' : `Countryside: downloading map data${nChunks > 1 ? ` (part ${chunkState.filter(Boolean).length + 1} of ${need.length})` : ''}…`);
        await loadChunk(ci); if (stopped) return;
      }
      const cand = near.filter(([, w]) => !tiles.has(tileKey(w.i, w.j)) && [...w.chunks].every(c => chunkState[c] >= 2));
      if (cand.length) {
        if (!firstReady) msg('Countryside: building the scenery…');
        await buildTile(cand[0][1]);
        if (!firstReady && cand.length === 1) { firstReady = true; msg(''); o.ready && o.ready(srcNote); }
      } else if (!firstReady && tiles.size) { firstReady = true; msg(''); o.ready && o.ready(srcNote); }
      for (const [k] of tiles) { const [i, j] = k.split(',').map(Number); if (Math.hypot((i + 0.5) * TILE - rx, (j + 0.5) * TILE - rz) > DROP_R) dropTile(k); }
    } catch (e) { console.error(e); msg('Countryside error: ' + (e && e.message || e)); }
    busy = false;
  }
  const streamTimer = setInterval(stream, 250); stream();

  // ----- other riders (ghosts and computer riders): simple low-poly cyclists -----
  // Riders: physically-based materials, so they're lit by the same sun, sky and weather as the scenery.
  // Each rider is a few merged meshes (body, frame, two wheels) plus moving legs, so a dozen stay cheap to draw.
  const RM = {
    body: new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.72, metalness: 0 }),
    frame: new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.3, metalness: 0.55 }),
    wheel: new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.55, metalness: 0.35 }),
    shorts: new THREE.MeshStandardMaterial({ color: 0x18181b, roughness: 0.6 }), skin: new THREE.MeshStandardMaterial({ color: 0xc98e6b, roughness: 0.65 }),
    shoe: new THREE.MeshStandardMaterial({ color: 0xeeeeee, roughness: 0.45 }), crank: new THREE.MeshStandardMaterial({ color: 0x3a3d42, roughness: 0.35, metalness: 0.7 }),
  };
  const RMg = Object.fromEntries(Object.entries(RM).map(([k, m]) => { const c = m.clone(); c.transparent = true; c.opacity = 0.55; c.depthWrite = false; return [k, c]; }));   // ghosts
  const RG = { limb: new THREE.CylinderGeometry(1, 0.78, 1, 12, 1, true), shoe: new THREE.CapsuleGeometry(0.042, 0.15, 4, 10), crank: new THREE.BoxGeometry(0.02, 1, 0.012) };
  const Y = new THREE.Vector3(0, 1, 0), tmpA = new THREE.Vector3();
  function limb(mesh, a, b, r) { tmpA.subVectors(b, a); const L = tmpA.length(); mesh.position.copy(a).addScaledVector(tmpA, 0.5); mesh.quaternion.setFromUnitVectors(Y, tmpA.normalize()); mesh.scale.set(r, L, r); }
  // merge primitives into one geometry, each with its own colour
  function builder() {
    const pos = [], nor = [], col = [], m3 = new THREE.Matrix3(), v = new THREE.Vector3(), c = new THREE.Color();
    const add = (geo, mtx, hex) => {
      const g = geo.index ? geo.toNonIndexed() : geo, p = g.attributes.position, n = g.attributes.normal; m3.getNormalMatrix(mtx); c.set(hex);
      for (let i = 0; i < p.count; i++) { v.fromBufferAttribute(p, i).applyMatrix4(mtx); pos.push(v.x, v.y, v.z); v.fromBufferAttribute(n, i).applyMatrix3(m3).normalize(); nor.push(v.x, v.y, v.z); col.push(c.r, c.g, c.b); }
      if (g !== geo) g.dispose(); geo.dispose();
    };
    const tube = (a, b, r, hex, seg = 10) => { tmpA.subVectors(b, a); const L = tmpA.length(), q = new THREE.Quaternion().setFromUnitVectors(Y, tmpA.clone().normalize());
      add(new THREE.CylinderGeometry(r, r, L, seg), new THREE.Matrix4().compose(a.clone().addScaledVector(tmpA, 0.5), q, new THREE.Vector3(1, 1, 1)), hex); };
    const at = (geo, x, y, z, hex, rx = 0, ry = 0, rz = 0, sx = 1, sy = 1, sz = 1) => add(geo, new THREE.Matrix4().compose(new THREE.Vector3(x, y, z), new THREE.Quaternion().setFromEuler(new THREE.Euler(rx, ry, rz)), new THREE.Vector3(sx, sy, sz)), hex);
    const done = () => { const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setAttribute('normal', new THREE.Float32BufferAttribute(nor, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(col, 3)); g.computeBoundingSphere(); return g; };
    return { add, tube, at, done };
  }
  const V = (x, y, z) => new THREE.Vector3(x, y, z);
  const wheelGeo = (() => {   // tyre, rim, 20 spokes, hub
    const b = builder();
    b.add(new THREE.TorusGeometry(0.338, 0.014, 8, 44), new THREE.Matrix4(), '#161616');
    b.add(new THREE.TorusGeometry(0.312, 0.012, 6, 44), new THREE.Matrix4(), '#2b2e33');
    for (let k = 0; k < 20; k++) { const a = k / 20 * Math.PI * 2; b.tube(V(Math.cos(a) * 0.03, Math.sin(a) * 0.03, (k % 2 ? 1 : -1) * 0.02), V(Math.cos(a + 0.2) * 0.305, Math.sin(a + 0.2) * 0.305, 0), 0.0022, '#c9ccd2', 3); }
    b.add(new THREE.CylinderGeometry(0.025, 0.025, 0.1, 10), new THREE.Matrix4().makeRotationX(Math.PI / 2), '#9aa0a8');
    const g = b.done(); g.rotateY(Math.PI / 2); return g;
  })();
  // Planar shadows: each rider's meshes squashed onto the ground along the sun direction.
  // The stencil makes overlapping parts darken only once, like a real shadow.
  const shadowLayer = new THREE.Group(); scene.add(shadowLayer);
  const shMat = op => new THREE.MeshBasicMaterial({ color: 0x0a1405, transparent: true, opacity: op, depthWrite: false, polygonOffset: true, polygonOffsetFactor: -4, polygonOffsetUnits: -8,
    stencilWrite: true, stencilRef: 0, stencilFunc: THREE.EqualStencilFunc, stencilZPass: THREE.IncrementStencilOp, fog: true });
  const SH = shMat(0.55), SHG = shMat(0.25), shM = new THREE.Matrix4();
  function planarShadow(g) {
    const u = g.userData; if (!u.shadows) return;
    const lx = sunDir.x, ly = Math.max(0.28, sunDir.y), lz = sunDir.z, y0 = g.position.y + 0.03;   // plane y = y0, light direction towards the sun
    shM.set(ly, -lx, 0, lx * y0,  0, 0, 0, ly * y0,  0, -lz, ly, lz * y0,  0, 0, 0, ly);
    g.updateMatrixWorld(true);
    for (const [src, sm] of u.shadows) { sm.matrix.multiplyMatrices(shM, src.matrixWorld); sm.visible = g.visible && src.visible; }
  }
  function makeRider(col, ghost, seed) {
    const r = rng(seed * 7 + 3), g = new THREE.Group(), M2 = ghost ? RMg : RM, jersey = new THREE.Color(col), dark = jersey.clone().multiplyScalar(0.35);
    const skinTones = ['#e0ac8a', '#c98e6b', '#a8704f', '#8a5a3c', '#f1c3a1'], skin = skinTones[Math.floor(r() * skinTones.length)];
    const frameCol = ['#1d1f24', '#e9ecef', jersey.getStyle(), '#b71c1c', '#0d47a1'][Math.floor(r() * 5)], helmet = ['#ffffff', '#111111', jersey.getStyle()][Math.floor(r() * 3)];
    // frame (shiny): geometry of a road bike, forward is +z
    const fb = builder(), P = { hubR: V(0, 0.34, -0.5), hubF: V(0, 0.34, 0.5), bb: V(0, 0.29, -0.06), seat: V(0, 0.8, -0.18), head: V(0, 0.78, 0.36), headLo: V(0, 0.64, 0.4) };
    for (const [a, b, rr] of [['hubR', 'bb', 0.013], ['hubR', 'seat', 0.011], ['bb', 'seat', 0.018], ['seat', 'head', 0.017], ['bb', 'headLo', 0.022]]) fb.tube(P[a], P[b], rr, frameCol);
    fb.tube(P.headLo, V(0, 0.34, 0.48), 0.014, frameCol); fb.tube(P.head, P.headLo, 0.024, frameCol);
    fb.tube(P.seat, V(0, 0.88, -0.2), 0.012, '#2a2c30'); fb.tube(P.head, V(0, 0.86, 0.44), 0.015, '#2a2c30');
    fb.tube(V(-0.2, 0.86, 0.44), V(0.2, 0.86, 0.44), 0.013, '#1a1a1a');
    for (const sx of [-1, 1]) { fb.tube(V(sx * 0.2, 0.86, 0.44), V(sx * 0.2, 0.88, 0.52), 0.013, '#1a1a1a'); fb.tube(V(sx * 0.2, 0.88, 0.52), V(sx * 0.2, 0.74, 0.5), 0.013, '#1a1a1a'); }
    fb.at(new THREE.CylinderGeometry(0.1, 0.1, 0.008, 28), P.bb.x + 0.05, P.bb.y, P.bb.z, '#3a3d42', 0, 0, Math.PI / 2);   // chainring
    fb.at(new THREE.CapsuleGeometry(0.035, 0.18, 4, 8), 0, 0.9, -0.21, '#111111', Math.PI / 2, 0, 0, 1.4, 1, 0.55);   // saddle
    fb.at(new THREE.CylinderGeometry(0.035, 0.035, 0.2, 10), 0, 0.5, 0.12, '#d7dbe0', -0.95, 0, 0);   // bottle
    const frame = new THREE.Mesh(fb.done(), M2.frame);
    // body (matte): torso leaning forward, arms bent to the hoods, head up
    const bb = builder(), hip = V(0, 0.95, -0.17), sh = V(0, 1.27, 0.2), neck = V(0, 1.32, 0.26);
    { tmpA.subVectors(sh, hip); const L = tmpA.length(), q = new THREE.Quaternion().setFromUnitVectors(Y, tmpA.clone().normalize());
      bb.add(new THREE.CapsuleGeometry(0.135, L - 0.05, 6, 16), new THREE.Matrix4().compose(hip.clone().lerp(sh, 0.5), q, V(1.3, 1, 0.8)), jersey.getStyle());
      bb.add(new THREE.SphereGeometry(0.16, 16, 12), new THREE.Matrix4().compose(hip, q, V(1.15, 0.75, 0.95)), '#18181b'); }   // shorts / hips
    bb.at(new THREE.SphereGeometry(0.075, 12, 8), sh.x, sh.y - 0.01, sh.z - 0.02, jersey.getStyle(), 0, 0, 0, 2.6, 1, 1.1);   // shoulders
    bb.tube(sh, neck, 0.045, skin, 10);
    bb.at(new THREE.SphereGeometry(0.1, 18, 14), 0, 1.4, 0.33, skin, 0, 0, 0, 0.92, 1.05, 1.08);   // head
    bb.at(new THREE.SphereGeometry(0.125, 18, 10, 0, Math.PI * 2, 0, Math.PI * 0.55), 0, 1.415, 0.31, helmet, 0.3, 0, 0, 1, 0.95, 1.3);   // helmet
    bb.at(new THREE.TorusGeometry(0.07, 0.014, 6, 16, Math.PI), 0, 1.395, 0.425, '#0b0b0b', 0, 0, Math.PI, 1.15, 0.55, 1);   // glasses
    for (const sx of [-1, 1]) {
      const s0 = V(sx * 0.19, 1.25, 0.18), el = V(sx * 0.2, 1.05, 0.31), hd = V(sx * 0.2, 0.9, 0.47);
      bb.tube(s0, el, 0.048, jersey.getStyle(), 12); bb.at(new THREE.SphereGeometry(0.048, 10, 8), el.x, el.y, el.z, skin);
      bb.tube(el, hd, 0.036, skin, 12); bb.at(new THREE.SphereGeometry(0.042, 10, 8), hd.x, hd.y, hd.z, '#141414', 0, 0, 0, 1, 0.8, 1.4);   // gloves on the hoods
    }
    bb.tube(V(0, 1.24, 0.12), V(0, 1.0, -0.12), 0.06, dark.getStyle(), 10);   // jersey panel / pocket shading down the back
    const body = new THREE.Mesh(bb.done(), M2.body);
    const wr = new THREE.Mesh(wheelGeo, M2.wheel), wf = new THREE.Mesh(wheelGeo, M2.wheel); wr.position.copy(P.hubR); wf.position.copy(P.hubF);
    const legs = [-1, 1].map(sx => ({ sx, thigh: new THREE.Mesh(RG.limb, M2.shorts), shin: new THREE.Mesh(RG.limb, M2.skin), shoe: new THREE.Mesh(RG.shoe, M2.shoe), crank: new THREE.Mesh(RG.crank, M2.crank) }));
    const rig = new THREE.Group(); rig.add(body); g.add(frame, wr, wf, rig);
    for (const L of legs) { L.shin.material = M2.skin; g.add(L.thigh, L.shin, L.shoe, L.crank); }
    g.traverse(o => { if (o.isMesh) { o.castShadow = false; o.receiveShadow = true; } });
    const shadows = []; g.traverse(o => { if (o.isMesh) { const sm = new THREE.Mesh(o.geometry, ghost ? SHG : SH); sm.matrixAutoUpdate = false; sm.frustumCulled = false; sm.renderOrder = 1; shadowLayer.add(sm); shadows.push([o, sm]); } });
    g.userData = { wheels: [wr, wf], legs, hip, bb: P.bb, rig, sway: r() * 6, shadows };
    return g;
  }
  const _f = new THREE.Vector3(), _h = new THREE.Vector3(), _k = new THREE.Vector3(), _d = new THREE.Vector3(), _n = new THREE.Vector3(), _c = new THREE.Vector3();
  function poseRider(g, d) {
    const u = g.userData, crankA = d / (2.13 * 2.4) * Math.PI * 2;
    for (const w of u.wheels) w.rotation.x = d / 0.34;   // rolling forwards
    // upper body rocks very slightly with the pedal stroke
    u.rig.rotation.z = Math.sin(crankA) * 0.035; u.rig.position.y = Math.abs(Math.cos(crankA)) * 0.008;
    for (const L of u.legs) {
      const a = crankA + (L.sx > 0 ? 0 : Math.PI);
      // pedal goes over the top moving forwards (clockwise seen from the right): z = -cos, y = sin
      _f.set(L.sx * 0.115, u.bb.y + Math.sin(a) * 0.17, u.bb.z - Math.cos(a) * 0.17); _h.set(L.sx * 0.1, u.hip.y + u.rig.position.y, u.hip.z);
      const dd = Math.min(_h.distanceTo(_f), 0.89), l = 0.45, hgt = Math.sqrt(Math.max(0, l * l - dd * dd / 4));
      _d.subVectors(_f, _h).normalize(); _n.set(0, -_d.z, _d.y).normalize(); if (_n.z < 0) _n.negate();
      _k.copy(_h).lerp(_f, 0.5).addScaledVector(_n, hgt);
      limb(L.thigh, _h, _k, 0.075); limb(L.shin, _k, _f, 0.05);
      L.shoe.position.set(_f.x, _f.y + 0.015, _f.z + 0.03); L.shoe.rotation.set(Math.PI / 2 - 0.12 + Math.sin(a) * 0.12, 0, 0);
      _c.set(L.sx * 0.09, u.bb.y, u.bb.z); limb(L.crank, _c, _f.clone().setX(L.sx * 0.09), 1);
    }
  }
  const riderObjs = new Map();
  // lean into bends like a real bike: tan(lean) = v^2 * curvature / g  (positive = turning/leaning left)
  function leanFor(posFn, d, v) {
    const [ax, az] = posFn(d - 12), [bx, bz] = posFn(d), [cx2, cz2] = posFn(d + 12);
    const ux = bx - ax, uz = bz - az, wx2 = cx2 - bx, wz2 = cz2 - bz, l1 = Math.hypot(ux, uz) || 1, l2 = Math.hypot(wx2, wz2) || 1;
    const turn = Math.asin(Math.max(-1, Math.min(1, (uz * wx2 - ux * wz2) / (l1 * l2))));   // heading change over ~12 m
    const k = turn / ((l1 + l2) / 2);
    return Math.max(-0.55, Math.min(0.55, Math.atan(v * v * k / 9.81)));
  }
  // ----- grass tufts on the verges near you (rebuilt as you move) -----
  const tuftGeo = (() => {
    const pos = [], col = [];
    for (let b = 0; b < 14; b++) {
      const a = b / 14 * Math.PI * 2 + hash2(b, 3) * 0.8, r0 = 0.03 + hash2(b, 9) * 0.12, h = 0.3 + hash2(b, 5) * 0.35, lean = 0.06 + hash2(b, 7) * 0.16, w = 0.022;
      const bx = Math.cos(a) * r0, bz = Math.sin(a) * r0, tx = bx + Math.cos(a) * lean, tz = bz + Math.sin(a) * lean, px = -Math.sin(a) * w, pz = Math.cos(a) * w;
      // both windings, so either side is lit like the ground
      pos.push(bx - px, 0, bz - pz, bx + px, 0, bz + pz, tx, h, tz, bx + px, 0, bz + pz, bx - px, 0, bz - pz, tx, h, tz);
      for (let k = 0; k < 2; k++) col.push(0.5, 0.58, 0.36, 0.5, 0.58, 0.36, 1.0, 1.02, 0.85);
    }
    const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(col, 3)); g.computeVertexNormals();
    const n = g.attributes.normal; for (let i = 0; i < n.count; i++) n.setXYZ(i, 0, 1, 0);   // lit like the ground
    return g;
  })();
  const GRASS_MAX = q === 'fast' ? 3500 : 9000, grass = new THREE.InstancedMesh(tuftGeo, new THREE.MeshLambertMaterial({ vertexColors: true }), GRASS_MAX);
  grass.frustumCulled = false; grass.count = 0; scene.add(grass);
  let grassAt = null;
  function vergeDist(x, z) {   // distance from the nearest road edge (Infinity if no road nearby)
    const arr = laneGrid.get(Math.floor(x / LC) * 100003 + Math.floor(z / LC)); if (!arr) return Infinity;
    let best = Infinity; for (const sg of arr) { const d = segDist(x, z, sg[0], sg[1], sg[2], sg[3]) - sg[4] / 2; if (d < best) best = d; } return best;
  }
  function updateGrass(cx, cz) {
    if (grassAt && Math.hypot(cx - grassAt[0], cz - grassAt[1]) < 8) return;
    grassAt = [cx, cz];
    const R = 45, sp = 0.6, m = new THREE.Matrix4(), qq = new THREE.Quaternion(), sc = new THREE.Vector3(), ps = new THREE.Vector3(), c = new THREE.Color(); let n = 0;
    for (let gx = Math.floor((cx - R) / sp); gx <= (cx + R) / sp && n < GRASS_MAX; gx++) for (let gz = Math.floor((cz - R) / sp); gz <= (cz + R) / sp && n < GRASS_MAX; gz++) {
      const h1 = hash2(gx, gz), x = (gx + h1) * sp, z = (gz + hash2(gz, gx)) * sp; if (Math.hypot(x - cx, z - cz) > R) continue;
      const vd = vergeDist(x, z); if (!(vd > 0.35 && vd < 4.5) || h1 < 0.15) continue;
      const k = 0.5 + h1 * 0.6; ps.set(x, heightAt(x, z) - 0.03, z); qq.setFromAxisAngle(Y, h1 * 40); sc.set(k, k * (0.7 + hash2(gx * 3, gz) * 0.8), k);
      grass.setMatrixAt(n, m.compose(ps, qq, sc)); c.setHSL(0.19 + h1 * 0.07, 0.42, 0.3 + hash2(gz * 5, gx) * 0.1); grass.setColorAt(n, c); n++;
    }
    grass.count = n; grass.instanceMatrix.needsUpdate = true; if (grass.instanceColor) grass.instanceColor.needsUpdate = true;
  }

  function updateRiders(dt, camX, camZ) {
    const list = o.getRivals ? o.getRivals() : [];
    const seen = new Set();
    list.forEach((rv, k) => {
      const [ax, az] = posXZ(rv.d - 5), [bx, bz] = posXZ(rv.d + 5), L = Math.hypot(bx - ax, bz - az) || 1, dx = (bx - ax) / L, dz = (bz - az) / L;
      let [x, z] = posXZ(rv.d);
      if (rv.d < 0) { x += dx * rv.d; z += dz * rv.d; }   // on the start grid, behind the line
      const [ox, oz] = laneOffset(x, z, dx, dz); x += ox; z += oz;
      const side = ((k % 4) - 1.5) * 0.65 + (Math.floor(k / 4) % 2) * 0.3; x += dz * side; z -= dx * side;   // spread across the lane
      if (Math.hypot(x - camX, z - camZ) > 700) { const m0 = riderObjs.get(rv.id); if (m0) { m0.visible = false; planarShadow(m0); } return; }
      let m = riderObjs.get(rv.id); if (!m) { m = makeRider(rv.col, rv.ghost, rv.id + 1); scene.add(m); riderObjs.set(rv.id, m); }
      seen.add(rv.id); m.visible = true;
      const u = m.userData, v = u.lastD == null || dt <= 0 ? 0 : Math.max(0, Math.min(25, (rv.d - u.lastD) / dt));
      u.v = u.v == null ? v : u.v + (v - u.v) * Math.min(1, dt * 2); u.lastD = rv.d;
      const lean = leanFor(posXZ, rv.d, Math.min(14, u.v)); u.lean = (u.lean || 0) + (lean - (u.lean || 0)) * Math.min(1, dt * 3);
      m.position.set(x, heightAt(x, z), z); m.rotation.set(0, Math.atan2(dx, dz), -u.lean);
      poseRider(m, rv.d); planarShadow(m);
    });
    for (const [id, m] of riderObjs) if (!seen.has(id)) { m.visible = false; planarShadow(m); }
    const sunK = Math.max(0, Math.min(1, (sun.intensity - 0.35) / 1.6)); SH.opacity = 0.55 * sunK; SHG.opacity = 0.25 * sunK; shadowLayer.visible = sunK > 0.02;   // weaker sun, fainter shadows
  }

  // ----- race furniture: flamme rouge (1 km to go), barriers, finish gantry -----
  const RF = { red: new THREE.MeshLambertMaterial({ color: 0xd8222a }), white: new THREE.MeshLambertMaterial({ color: 0xf2f2f2 }), grey: new THREE.MeshLambertMaterial({ color: 0x8b9096 }) };
  const bannerTex = (text, bg, fg, w, h, checks) => {
    const c = canvas(w, h), g = c.getContext('2d'); g.fillStyle = bg; g.fillRect(0, 0, w, h);
    if (checks) { const sq = h / 4; for (let y = 0; y < 4; y++) for (let x = 0; x * sq < w; x++) if ((x + y) % 2 === 0 && (x * sq < w * 0.18 || x * sq > w * 0.82)) { g.fillStyle = '#111'; g.fillRect(x * sq, y * sq, sq, sq); } }
    g.fillStyle = fg; g.font = `bold ${Math.round(h * 0.62)}px Helvetica, Arial, sans-serif`; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText(text, w / 2, h / 2 + 2);
    return tex(c, false);
  };
  const T2 = { kite: bannerTex('1 KM', '#d8222a', '#ffffff', 512, 128), finish: bannerTex('FINISH', '#ffffff', '#111111', 1024, 128, true) };
  { const c = canvas(64, 64), g = c.getContext('2d'); g.clearRect(0, 0, 64, 64); g.fillStyle = '#c9ccd0'; g.fillRect(0, 0, 64, 5); g.fillRect(0, 50, 64, 5); g.fillRect(0, 0, 4, 64); g.fillRect(60, 0, 4, 64); for (let x = 9; x < 60; x += 7) g.fillRect(x, 5, 2, 45); T2.fence = tex(c, true); }
  RF.fence = new THREE.MeshLambertMaterial({ map: T2.fence, transparent: true, alphaTest: 0.5, side: THREE.DoubleSide });
  RF.kite = new THREE.MeshLambertMaterial({ map: T2.kite, side: THREE.DoubleSide }); RF.finish = new THREE.MeshLambertMaterial({ map: T2.finish, side: THREE.DoubleSide });
  RF.line = new THREE.MeshLambertMaterial({ map: (() => { const c = canvas(64, 16), g = c.getContext('2d'); for (let x = 0; x < 16; x++) for (let y = 0; y < 4; y++) { g.fillStyle = (x + y) % 2 ? '#111' : '#f4f4f4'; g.fillRect(x * 4, y * 4, 4, 4); } const t = tex(c, true); t.magFilter = THREE.NearestFilter; return t; })(), polygonOffset: true, polygonOffsetFactor: -6, polygonOffsetUnits: -10 });
  let furn = null, furnKey = '', furnRough = false, furnAt = 0;
  // the road the route follows, as a smooth centre line: GPS points snapped to the OpenStreetMap road,
  // with the snap offsets smoothed so the barriers follow the kerb instead of the GPS wobble
  function centreLine(d0, d1, step) {
    const st = [];
    for (let d = d0; d <= d1 + 1e-6; d += step) {
      const [ax, az] = smoothXZ(d - 8), [bx, bz] = smoothXZ(d + 8), L = Math.hypot(bx - ax, bz - az) || 1, dx = (bx - ax) / L, dz = (bz - az) / L, [x, z] = smoothXZ(d);
      const r = roadAt(x, z, dx, dz); st.push({ d, x, z, dx, dz, ox: r ? r.x - x : null, oz: r ? r.z - z : null, w: r ? r.w : null });
    }
    const known = st.filter(p => p.ox != null);
    const ws = known.map(p => p.w).sort((a, b) => a - b), w = Math.max(4.5, ws.length ? ws[ws.length >> 1] : 6);
    for (let i = 0; i < st.length; i++) if (st[i].ox == null) {   // fill gaps from the nearest snapped point
      let best = null, bd = Infinity; for (const k of known) { const dd = Math.abs(k.d - st[i].d); if (dd < bd) { bd = dd; best = k; } }
      st[i].ox = best && bd < 60 ? best.ox : 0; st[i].oz = best && bd < 60 ? best.oz : 0;
    }
    const W = Math.max(1, Math.round(12 / step));
    return st.map((p, i) => { let sx = 0, sz = 0, n = 0; for (let k = Math.max(0, i - W); k <= Math.min(st.length - 1, i + W); k++) { sx += st[k].ox; sz += st[k].oz; n++; } return { x: p.x + sx / n, z: p.z + sz / n, dx: p.dx, dz: p.dz, w }; });
  }
  const across = d => { const c = centreLine(d - 24, d + 24, 4); return c[c.length >> 1]; };
  function arch(d, kind) {
    const a = across(d), g = new THREE.Group(), half = a.w / 2 + 1.2, nx = a.dz, nz = -a.dx;   // left of travel
    const y0 = Math.min(heightAt(a.x + nx * half, a.z + nz * half), heightAt(a.x - nx * half, a.z - nz * half));
    g.position.set(a.x, y0, a.z); g.rotation.y = Math.atan2(a.dx, a.dz);
    if (kind === 'flamme') {   // red inflatable arch with the 1 km banner and the red triangle
      const tor = new THREE.Mesh(new THREE.TorusGeometry(half, 0.45, 12, 40, Math.PI), RF.red); tor.castShadow = true; g.add(tor);
      const ban = new THREE.Mesh(new THREE.PlaneGeometry(3.2, 0.8), RF.kite); ban.position.set(0, half - 0.25, 0); g.add(ban);
      const tri = new THREE.Shape(); tri.moveTo(-0.7, 0); tri.lineTo(0.7, 0); tri.lineTo(0, -1.1); tri.lineTo(-0.7, 0);
      const fl = new THREE.Mesh(new THREE.ShapeGeometry(tri), RF.red); fl.material.side = THREE.DoubleSide; fl.position.set(0, half - 0.75, 0.05); g.add(fl);
    } else {   // finish gantry: posts, banner, chequered line
      for (const sx of [-1, 1]) { const p = new THREE.Mesh(new THREE.BoxGeometry(0.45, 7, 0.45), RF.grey); p.position.set(sx * half, 3.5, 0); p.castShadow = true; g.add(p); }
      const beam = new THREE.Mesh(new THREE.BoxGeometry(half * 2 + 0.6, 2, 0.4), [RF.grey, RF.grey, RF.grey, RF.grey, RF.finish, RF.finish]); beam.position.set(0, 6.2, 0); beam.castShadow = true; g.add(beam);
      const line = new THREE.Mesh(new THREE.PlaneGeometry(a.w, 0.6), RF.line); line.rotation.x = -Math.PI / 2; line.position.set(0, heightAt(a.x, a.z) - y0 + 0.16, 0); line.material.map.repeat.set(a.w / 1.2, 1); g.add(line);
    }
    return g;
  }
  function fences(d0, d1) {   // crowd barriers both sides from the flamme rouge to just past the line
    const pos = [], uv = [], idx = [], line = centreLine(d0, d1, 2.5);
    for (const side of [1, -1]) {
      let u = 0, prev = null, base = pos.length / 3, n = 0;
      for (const a of line) {
        const off = a.w / 2 + 0.8, x = a.x + a.dz * off * side, z = a.z - a.dx * off * side, y = heightAt(x, z);
        if (prev) u += Math.hypot(x - prev[0], z - prev[1]) / 2.3; prev = [x, z];
        pos.push(x, y, z, x, y + 1.1, z); uv.push(u, 0, u, 1);
        if (n) { const p = base + (n - 1) * 2; idx.push(p, p + 2, p + 1, p + 1, p + 2, p + 3); } n++;
      }
    }
    const m = new THREE.Mesh(mkGeo(pos, uv, null, idx), RF.fence); m.castShadow = true; return m;
  }
  function updateFurniture() {
    let mk = o.getMarks ? o.getMarks() : null;
    if (mk && mk.finish != null && camD < (mk.flamme ?? mk.finish - 400) - 1300) mk = null;   // not on the run-in yet
    const key = mk ? `${mk.flamme}|${mk.finish}|${chunkState.join('')}` : '';
    if (key === furnKey && !(furnRough && performance.now() - furnAt > 3000)) return;   // rebuild when map data arrives or terrain was missing
    if (furn) { scene.remove(furn); furn.traverse(c => { if (c.geometry) c.geometry.dispose(); }); furn = null; }
    furnKey = key; if (!mk || mk.finish == null) return;
    const miss0 = demMiss;
    furn = new THREE.Group();
    if (mk.flamme != null) { furn.add(arch(mk.flamme, 'flamme')); furn.add(fences(mk.flamme, Math.min(total, mk.finish + 60))); }
    else furn.add(fences(Math.max(0, mk.finish - 400), Math.min(total, mk.finish + 60)));
    furn.add(arch(mk.finish, 'finish'));
    scene.add(furn); furnRough = demMiss !== miss0; furnAt = performance.now();
    if (furnRough) { const [ax, az] = posXZ(mk.flamme ?? Math.max(0, mk.finish - 400)), [bx, bz] = posXZ(mk.finish); ensureDem(Math.min(ax, bx) - 60, Math.min(az, bz) - 60, Math.max(ax, bx) + 60, Math.max(az, bz) + 60); }
  }

  // ----- camera follows the rider -----
  // rear-view mirror: riders behind you are otherwise never on screen
  const mirCam = new THREE.PerspectiveCamera(38, 16 / 9, 0.3, 6000);
  const mirLbl = document.createElement('div');
  mirLbl.style.cssText = 'position:absolute;left:50%;transform:translateX(-50%);pointer-events:none;border:2px solid rgba(20,20,20,.85);border-radius:10px;box-shadow:0 2px 10px rgba(0,0,0,.4);display:none';
  mirLbl.innerHTML = '<span style="position:absolute;left:6px;bottom:3px;font:600 11px system-ui,sans-serif;color:#fff;text-shadow:0 1px 2px #000">Behind</span>';
  el.appendChild(mirLbl);
  let mirOn = false, mirHold = 0;
  function mirror(w, h, eye) {
    const list = o.getRivals ? o.getRivals() : [], d0 = o.getD();
    const near = list.some(rv => rv.d < d0 - 0.5 && rv.d > d0 - 90);
    mirHold = near ? 2 : Math.max(0, mirHold - 1 / 60); const show = mirHold > 0 && eye <= 5;
    if (show !== mirOn) { mirOn = show; mirLbl.style.display = show ? 'block' : 'none'; }
    if (!show) return;
    const mw = Math.round(Math.min(w * 0.34, 420)), mh = Math.round(mw * 0.32), top = Math.round(Math.max(56, h * 0.09)), left = Math.round((w - mw) / 2);
    Object.assign(mirLbl.style, { top: top - 2 + 'px', width: mw + 'px', height: mh + 'px' });
    const [bx, bz] = smoothXZ(camD - 40);
    mirCam.position.copy(camera.position); mirCam.position.y += 0.15; mirCam.lookAt(bx, heightAt(bx, bz) + 1.3, bz);
    mirCam.aspect = mw / mh; mirCam.updateProjectionMatrix();
    const su = renderer.shadowMap.autoUpdate; renderer.shadowMap.autoUpdate = false;
    renderer.setScissorTest(true); renderer.setViewport(left, h - top - mh, mw, mh); renderer.setScissor(left, h - top - mh, mw, mh);
    renderer.render(scene, mirCam);
    renderer.setScissorTest(false); renderer.setViewport(0, 0, w, h); renderer.shadowMap.autoUpdate = su;
  }
  let frameN = 0; let last = performance.now(), look = null, eyeY = null, raf = 0, camLean = 0, camV = 0; const lane = [0, 0];
  const smoothXZ = d => { let sx = 0, sz = 0; for (const k of [-10, -5, 0, 5, 10]) { const [x, z] = posXZ(d + k); sx += x; sz += z; } return [sx / 5, sz / 5]; };
  function frame(now) {
    raf = requestAnimationFrame(frame);
    const dt = Math.min(0.25, (now - last) / 1000); last = now;
    const w = el.clientWidth || 1, h = el.clientHeight || 1;
    if (renderer.domElement.width !== Math.round(w * renderer.getPixelRatio()) || renderer.domElement.height !== Math.round(h * renderer.getPixelRatio())) { renderer.setSize(w, h, false); camera.aspect = w / h; camera.updateProjectionMatrix(); }
    camV += (o.getMps() - camV) * Math.min(1, dt * 2.2);
    { const err = o.getD() - camD; if (Math.abs(err) > 80) camD = o.getD(); else camD += camV * dt + err * Math.min(1, dt * 0.6); }
    camD = Math.max(0, Math.min(total, camD));
    const eye = o.getEye(), back = eye > 3 ? eye * 1.3 : 0;
    let [cx, cz] = smoothXZ(camD - back), [tx, tz] = smoothXZ(camD + (eye > 3 ? 25 + eye : 30));
    { const [ax, az] = smoothXZ(camD - 6), [bx, bz] = smoothXZ(camD + 6), L = Math.hypot(bx - ax, bz - az) || 1, [rx, rz] = smoothXZ(camD);
      const [ox, oz] = laneOffset(rx, rz, (bx - ax) / L, (bz - az) / L);
      lane[0] += (ox - lane[0]) * Math.min(1, dt * 1.2); lane[1] += (oz - lane[1]) * Math.min(1, dt * 1.2);
      cx += lane[0]; cz += lane[1]; tx += lane[0]; tz += lane[1]; }
    const gy = heightAt(cx, cz), want = gy + eye;
    eyeY = eyeY == null ? want : eyeY + (want - eyeY) * Math.min(1, dt * 4);
    const ty = eye > 3 ? heightAt(tx, tz) + 1 : heightAt(tx, tz) + eye * 0.85;
    const target = new THREE.Vector3(tx, ty, tz);
    look = look ? look.lerp(target, Math.min(1, dt * 1.8)) : target;
    camera.position.set(cx, eyeY, cz); camera.lookAt(look);
    { const want = eye <= 3 ? leanFor(smoothXZ, camD, Math.min(14, Math.abs(o.getMps()))) * Math.sign(o.getMps() || 1) : 0;
      camLean += (want - camLean) * Math.min(1, dt * 2.5); camera.rotateZ(camLean); }
    sky.position.copy(camera.position); clouds.position.set(cx, 0, cz);
    clouds.children.forEach((s, k) => { s.position.x += dt * (3 + (k % 3)) * (wx.rain ? 2 : 1); if (s.position.x > 3500) s.position.x -= 7000; });
    if (rain.visible) { rain.position.set(cx, eyeY - 8, cz); const p = rainGeo.attributes.position.array, fall = dt * 11;
      for (let i = 0; i < p.length; i += 6) { p[i + 1] -= fall; p[i + 4] -= fall; p[i] -= fall * 0.08; p[i + 3] -= fall * 0.08; if (p[i + 1] < 0) { p[i + 1] += 30; p[i + 4] += 30; p[i] += 2.4; p[i + 3] += 2.4; } }
      rainGeo.attributes.position.needsUpdate = true; }
    updateGrass(cx, cz);
    const fwd = new THREE.Vector3(tx - cx, 0, tz - cz).normalize();
    sun.target.position.set(cx + fwd.x * 50, gy, cz + fwd.z * 50); sun.position.copy(sun.target.position).addScaledVector(sunDir, 400);
    updateRiders(dt, cx, cz);
    if ((frameN = (frameN + 1) % 30) === 0) updateFurniture();
    renderer.render(scene, camera);
    mirror(w, h, eye);
  }
  setWeather(o.weather || 'sunny');
  raf = requestAnimationFrame(frame);

  return {
    setWeather,
    stop() {
      stopped = true; cancelAnimationFrame(raf); mirLbl.remove(); clearInterval(streamTimer);
      for (const k of [...tiles.keys()]) dropTile(k);
      for (const m of riderObjs.values()) { scene.remove(m); m.traverse(c => { if (c.isMesh && c.geometry !== wheelGeo && !Object.values(RG).includes(c.geometry)) c.geometry.dispose(); }); }
      Object.values(RMg).forEach(m => m.dispose()); wheelGeo.dispose();
      if (furn) scene.remove(furn); Object.values(RF).forEach(m => m.dispose()); Object.values(T2).forEach(t => t.dispose());
      Object.values(RM).forEach(m => m.dispose()); Object.values(RG).forEach(g => g.dispose()); grass.geometry.dispose(); grass.material.dispose(); rainGeo.dispose(); rain.material.dispose();
      Object.values(M).forEach(m => m.dispose()); Object.values(T).forEach(t => t.dispose && t.dispose()); Object.values(G).forEach(g => g.dispose());
      renderer.dispose(); try { renderer.forceContextLoss(); } catch (e) {} renderer.domElement.remove();
    },
    credit: '© OpenStreetMap contributors (Overpass API) · Terrain: AWS Terrain Tiles · Rendered with three.js'
  };
}
