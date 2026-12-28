import { log } from './log.js';
class Box { v = 1; }
const box = new Box(), given = { x: 1 };
let o = $state({ a: { b: [1, { c: 2 }] }, box }), list = $state([3, 1]);
$effect.root(() => {
	$effect(() => { log('keys', Object.keys(o), 'z' in o); });
	$effect(() => { log('list', list.length, list.map((x) => x * 2), list.includes(5)); });
	$effect(() => { log('deep', o.a?.b[1].c); });
});
export function deep() { o.a.b[1].c++; o.a.b.push({ c: 9 }); o.box.v = 2; log(o.box === box, o.a.b[2].c); }
export function keys() { o.z = 1; delete o.a; }
export function array() { list.push(5); list[4] = 6; list.length = 4; log(list.pop(), list.join(), list.filter((x) => x).concat([0])); }
export function same() { o.g = given; o.g.x = 2; log(o.g === given, given.x, o.g === o.g); list[0] = list[0]; }
export function snap() { const s = $state.snapshot(o); s.g.x = 3; log(s, o.g.x, $state.eager(list.length)); $effect.root(() => { log($effect.pending()); }); const { z, ...rest } = o; log(z, rest); }
