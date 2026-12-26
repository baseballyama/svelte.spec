<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	const o0 = new EventTarget();
	const o1 = new (class { get g0() { return v0; } get g1() { return v1; } })();
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ target: o0, fn: f0, inst: o1, k: 1 });
	function f0(el, arg) { host(el); const made = { update(arg) { method(this === made, arguments, 1); log('update'); } }; return made; }
	function p0() { log('param'); return v2; }
	let shown = $state(true);
	const ops = [
		() => { v0 = 2; },
		() => { v1 = 2; },
		() => { v2.inst = null; },
		() => { v0 = 3; },
		() => { v2.k = 2; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()}></p>{/if}
