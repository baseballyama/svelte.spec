<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state({ a: 1, b: { c: [1, { e: 1 }] } });
	let v1 = $state(1);
	function f0(el, arg) { host(el); const made = { update(arg) { method(this === made, arguments, 1); log('update'); } }; return made; }
	function p0() { log('array', v1); return [v0]; }
	function p1() { log('function', v1); return f0; }
	function p2() { log('below', v1); return { o: { p: v0 }, l: [v0] }; }
	function p3() { log('property', v1); return v0.a; }
	let shown = $state(true);
	const ops = [
		() => { v0.b.c[1].e = 2; },
		() => { v0.z = 2; },
		() => { v0.a = 2; },
		() => { v1 = 2; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()} use:f0={p1()} use:f0={p2()} use:f0={p3()}></p>{/if}
