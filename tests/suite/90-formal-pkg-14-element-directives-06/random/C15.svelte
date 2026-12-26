<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1, b: { c: 1 } });
	let v3 = $state.raw(f2);
	const d0 = $derived(((v0 + v1) % 2));
	function f0(el, arg) { host(el); log('f0'); $effect(() => { log('f0+', v2.z); return () => { log('f0+ gone'); }; }); untrack(() => { log('f0?', v1); }); const made = { update(arg) { method(this === made, arguments, 1); log('f0.update'); $effect(() => { log('f0.update+', v2.b.c); return () => { log('f0.update+ gone'); }; }); }, destroy() { method(this === made, arguments, 0); log('f0.destroy', v2.b.c, v0); } }; return made; }
	function f1(el, arg) { host(el); log('f1'); const made = { update(arg) { method(this === made, arguments, 1); log('f1.update', v2.a, v2.b.c); } }; return made; }
	function f2(el, arg) { host(el); log('f2'); $effect(() => { log('f2+', v1); return () => { log('f2+ gone'); }; }); untrack(() => { log('f2?', d0); }); return () => { log('f2 gone'); }; }
	function f3(el, arg) { host(el); log('f3', v1); }
	function p0() { log('param 0'); return (v1 % 2); }
	function p1() { log('expr 1'); return f2; }
	let shown = $state(true);
	const ops = [
		() => { v2.a = 2; delete v2.z; },
		() => { delete v2.y; v2.b.c = 2; },
		() => { delete v2.y; },
		() => { v3 = null; v2.b = { c: 1 }; },
		() => { v1 = 1; },
		() => { v2.b = { c: 0 }; delete v2.z; },
		() => { v2.y = 2; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()} {@attach p1()}></p>{/if}
