<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	const y0 = Symbol('y0');
	let v0 = $state({ a: 1, [y0]: 1 });
	function f0(el, arg) { host(el); const made = { update(arg) { method(this === made, arguments, 1); log('update'); } }; return made; }
	function p0() { log('param'); return v0; }
	let shown = $state(true);
	const ops = [
		() => { v0[y0] = 2; },
		() => { v0.a = 2; },
		() => { v0[y0] = 3; },
		() => { delete v0[y0]; },
		() => { v0[y0] = 4; },
		() => { v0[y0] = 5; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()}></p>{/if}
