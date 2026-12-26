<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1, b: { c: 1 } });
	let v3 = $state.raw(f2);
	const d0 = $derived(((v0 + v1) % 2));
	function f0(el, arg) { host(el); log('f0'); const made = { update(arg) { method(this === made, arguments, 1); log('f0.update', v1); }, destroy() { method(this === made, arguments, 0); log('f0.destroy'); } }; return made; }
	function f1(el, arg) { host(el); log('f1', v2.a); const made = { update(arg) { method(this === made, arguments, 1); log('f1.update', v0); untrack(() => { log('f1.update?', d0); }); } }; return made; }
	function f2(el, arg) { host(el); log('f2', v2.z); return () => { log('f2 gone'); }; }
	function f3(el, arg) { host(el); log('f3', v2.z); }
	function p0() { log('param 0'); return v2.b; }
	function p1() { log('expr 1'); return f2; }
	function p2() { log('param 2'); return [v2]; }
	let shown = $state(true);
	const ops = [
		() => { v2.b.c = 2; },
		() => { v2.a = 2; v3 = null; },
		() => { v2.b = { c: 0 }; delete v2.y; },
		() => { v1 = 2; },
		() => { v2.b = { c: 2 }; v3 = f2; },
		() => { v2.a = 1; v2.b.c = 0; },
		() => { v2.b = { c: 1 }; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()} {@attach p1()} use:f1={p2()}></p>{/if}
