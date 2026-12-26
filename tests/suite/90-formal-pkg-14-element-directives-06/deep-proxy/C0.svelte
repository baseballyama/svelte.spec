<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state({ a: 1, b: { c: [1, { e: 1 }] } });
	function f0(el, arg) { host(el); const made = { update(arg) { method(this === made, arguments, 1); log('update', arg.a, arg.b.c.length); } }; return made; }
	function p0() { log('param', v0); return v0; }
	let shown = $state(true);
	const ops = [
		() => { v0.a = 2; },
		() => { v0.a = 2; },
		() => { v0.b.c[1].e = 2; },
		() => { v0.b.c[0] = 7; },
		() => { v0.n = 1; },
		() => { v0.b.c[1].n = undefined; },
		() => { v0.b.c[1].n = 3; },
		() => { delete v0.n; },
		() => { delete v0.n; },
		() => { v0.b = { c: [5] }; },
		() => { v0.b.c[0] = 6; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()}></p>{/if}
