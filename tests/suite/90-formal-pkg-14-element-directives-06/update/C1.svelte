<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	const d0 = $derived((v0 % 3));
	function f0(el, arg) { host(el); log('a', arg); const made = { update(arg) { method(this === made, arguments, 1); log('a.update', arg); }, destroy() { method(this === made, arguments, 0); log('a.destroy'); } }; return made; }
	function f1(el, arg) { host(el); log('b', arg); }
	function f2(el, arg) { host(el); log('c', arg); const made = { destroy() { method(this === made, arguments, 0); log('c.destroy'); } }; return made; }
	function p0() { log('param', d0); return d0; }
	function p1() { log('param', v0); return v0; }
	function p2() { log('param', (v0 + v1)); return (v0 + v1); }
	function p3() { log('param', v1); return v1; }
	let shown = $state(true);
	const ops = [
		() => { v0 = 4; },
		() => { v0 = 5; },
		() => { v0 = 6; v1 = 0; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()} use:f1={p1()} use:f0={p2()} use:f2={p3()}></p>{/if}
