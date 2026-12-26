<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1, b: { c: 1 } });
	let v3 = $state.raw(f2);
	const d0 = $derived(((v0 + v1) % 2));
	function f0(el, arg) { host(el); log('f0'); const made = { update(arg) { method(this === made, arguments, 1); log('f0.update', v2.z); untrack(() => { log('f0.update?', v0); }); }, destroy() { method(this === made, arguments, 0); log('f0.destroy', v0, v2.z); } }; return made; }
	function f1(el, arg) { host(el); log('f1', v0, v2.a); untrack(() => { log('f1?', v0); }); const made = { update(arg) { method(this === made, arguments, 1); log('f1.update'); $effect(() => { log('f1.update+', v2.z); return () => { log('f1.update+ gone'); }; }); untrack(() => { log('f1.update?', v2.z); }); } }; return made; }
	function f2(el, arg) { host(el); log('f2', v1, v2.z); $effect(() => { log('f2+', v2.a); return () => { log('f2+ gone'); }; }); return () => { log('f2 gone'); }; }
	function f3(el, arg) { host(el); log('f3', v2.z); untrack(() => { log('f3?', v2.b.c); }); }
	function p0() { log('param 0'); return [v2]; }
	function p1() { log('param 1'); return v2.b; }
	let shown = $state(true);
	const ops = [
		() => { v2.b = { c: 0 }; v0 = 1; },
		() => { v2.b.c = 2; },
		() => { v2.a = 0; },
		() => { v2.b.c = 0; v2.a = 0; },
		() => { delete v2.z; v2.b.c = 2; },
		() => { delete v2.z; },
		() => { v0 = 2; v3 = f2; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()} use:f0={p1()}></p>{/if}
