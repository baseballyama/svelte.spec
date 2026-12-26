<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state.raw(f0);
	let v1 = $state.raw(undefined);
	let v2 = $state.raw(f0);
	let v3 = $state(1);
	function f0(el, arg) { host(el); log('a', arg); const made = { update(arg) { method(this === made, arguments, 1); log('a.update', arg); }, destroy() { method(this === made, arguments, 0); log('a.destroy'); } }; return made; }
	function f1(el, arg) { host(el); log('b', arg); const made = { update(arg) { method(this === made, arguments, 1); log('b.update', arg); }, destroy() { method(this === made, arguments, 0); log('b.destroy'); } }; return made; }
	function p0() { log('param', v3); return v3; }
	function p1() { log('param', v3); return v3; }
	let shown = $state(true);
	const ops = [
		() => { v0 = f1; v1 = f1; v2 = f1; },
		() => { v3 = 2; },
		() => { v0 = undefined; v2 = null; },
		() => { v3 = 3; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:v0={p0()} use:v1={p1()} use:v2></p>{/if}
