<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state({ x: 1 });
	let v1 = $state.raw({ p: v0 });
	let v2 = $state.raw([v0]);
	function f0(el, arg) { host(el); const made = { update(arg) { method(this === made, arguments, 1); log('update'); } }; return made; }
	function f1(el, arg) { host(el); log('no update'); const made = { destroy() { method(this === made, arguments, 0); log('destroy'); } }; return made; }
	function p0() { log('object'); return v1; }
	function p1() { log('array'); return v2; }
	function p2() { log('unused'); return v0; }
	let shown = $state(true);
	const ops = [
		() => { v0.x = 2; },
		() => { v1 = { p: v0 }; },
		() => { v2 = [v0]; },
		() => { v0.x = 3; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()} use:f0={p1()} use:f1={p2()}></p>{/if}
