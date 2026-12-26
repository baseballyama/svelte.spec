<script>
	import { J } from './lib.js';
	let k = $state('key');
	let o = $state({ a: 1, b: { c: 2, d: [3, 4, 5] }, e: undefined, key: 6, x: 7 });
</script>

{#snippet f({ a, b: { c, d: [, d, ...ds] }, e = a + c, [k]: v, ...rest })}<i>{a} {c} {d} {J(ds)} {e} {v} {J(rest)}</i>{/snippet}{@render f(o)}{#snippet g([a, { b = a, 'c-d': c } = {}, , ...r] = [1], { 0: z, length } = r)}<u>{a} {b} [{c}] {J(r)} [{z}] {length}</u>{/snippet}{@render g()}{@render g([2, { 'c-d': 3 }, 4, 5, 6])}{@render g([null, undefined], 'xy')}{#snippet h(k, { [k]: v, [k + 1]: w = k, ...r }, { [v]: y } = { q: 'y' })}<b>{v} {w} {y} {J(r)}</b>{/snippet}{@render h('p', { p: 'q', p1: undefined, s: 1 })}<button onclick={() => { o = { b: { c: 'c', d: ['x', 'y', 'z'] }, a: 'a', e: 'e', key: null }; k = 'a' }}>x</button>
