<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1, b: { c: 1 } });
	let v3 = $state.raw(f2);
	const d0 = $derived(((v0 + v1) % 2));
	function f0(el, arg) { host(el); log('f0'); const made = { update(arg) { method(this === made, arguments, 1); log('f0.update', v1, v0); }, destroy() { method(this === made, arguments, 0); log('f0.destroy'); } }; return made; }
	function f1(el, arg) { host(el); log('f1', v2.z); const made = { update(arg) { method(this === made, arguments, 1); log('f1.update'); } }; return made; }
	function f2(el, arg) { host(el); log('f2'); return () => { log('f2 gone'); }; }
	function f3(el, arg) { host(el); log('f3', d0); }
	function p0() { log('param 0'); return { p: v2 }; }
	function p1() { log('param 1'); return [v2]; }
	function p2() { log('expr 2'); return v3; }
	let shown = $state(true);
	const ops = [
		() => { v2.a = 2; v2.b = { c: 2 }; },
		() => { v1 = 2; },
		() => { v3 = f2; v2.a = 0; },
		() => { v2.a = 1; delete v2.z; },
		() => { v3 = f2; v0 = 0; },
		() => { v2.b = { c: 1 }; },
		() => { delete v2.y; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()} use:f0={p1()} {@attach p2()}></p>{/if}
