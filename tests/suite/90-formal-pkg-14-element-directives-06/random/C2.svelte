<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1, b: { c: 1 } });
	let v3 = $state.raw(f2);
	const d0 = $derived(((v0 + v1) % 2));
	function f0(el, arg) { host(el); log('f0', v1); untrack(() => { log('f0?', v2.z); }); const made = { update(arg) { method(this === made, arguments, 1); log('f0.update', v0); }, destroy() { method(this === made, arguments, 0); log('f0.destroy', v1); } }; return made; }
	function f1(el, arg) { host(el); log('f1', v2.z, v2.b.c); const made = { update(arg) { method(this === made, arguments, 1); log('f1.update'); $effect(() => { log('f1.update+', v2.a); return () => { log('f1.update+ gone'); }; }); } }; return made; }
	function f2(el, arg) { host(el); log('f2', v2.a, v2.a); return () => { log('f2 gone'); }; }
	function f3(el, arg) { host(el); log('f3', v1, v2.z); }
	function p0() { log('param 0'); return { p: v2 }; }
	function p1() { log('expr 1'); return ((v0 % 2) ? f2 : f3); }
	let shown = $state(true);
	const ops = [
		() => { v0 = 2; },
		() => { v2.b = { c: 1 }; },
		() => { v2.b.c = 0; delete v2.y; },
		() => { v0 = 2; v2.z = 1; },
		() => { v1 = 2; v2.b.y = 1; },
		() => { v3 = f2; v3 = f3; },
		() => { v1 = 2; v3 = null; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()} {@attach p1()}></p>{/if}
