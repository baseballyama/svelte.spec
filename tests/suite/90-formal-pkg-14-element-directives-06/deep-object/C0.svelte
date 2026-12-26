<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state({ a: 1, b: { c: [1, { e: 1 }] } });
	let v1 = $state({ y: 1 });
	let v2 = $state(1);
	function f0(el, arg) { host(el); const made = { update(arg) { method(this === made, arguments, 1); log('update'); } }; return made; }
	function p0() { log('param'); return { p: v0, q: (v2 ? v1 : 0), r: 1 }; }
	let shown = $state(true);
	const ops = [
		() => { v0.b.c[1].e = 2; },
		() => { v1.y = 2; },
		() => { v1.z = 2; },
		() => { v2 = 0; },
		() => { v1.y = 3; },
		() => { v0.a = 3; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()}></p>{/if}
