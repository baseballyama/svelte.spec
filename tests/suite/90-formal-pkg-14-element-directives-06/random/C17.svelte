<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1, b: { c: 1 } });
	let v3 = $state.raw(f2);
	const d0 = $derived(((v0 + v1) % 2));
	function f0(el, arg) { host(el); log('f0', d0); $effect(() => { log('f0+', d0); return () => { log('f0+ gone'); }; }); untrack(() => { log('f0?', v2.z); }); const made = { update(arg) { method(this === made, arguments, 1); log('f0.update', v1); untrack(() => { log('f0.update?', v0); }); }, destroy() { method(this === made, arguments, 0); log('f0.destroy', v2.a, v2.b.c); } }; return made; }
	function f1(el, arg) { host(el); log('f1', d0); $effect(() => { log('f1+', v1); return () => { log('f1+ gone'); }; }); const made = { update(arg) { method(this === made, arguments, 1); log('f1.update', d0); $effect(() => { log('f1.update+', v2.z); return () => { log('f1.update+ gone'); }; }); } }; return made; }
	function f2(el, arg) { host(el); log('f2', v1, v2.z); $effect(() => { log('f2+', v2.a); return () => { log('f2+ gone'); }; }); return () => { log('f2 gone'); }; }
	function f3(el, arg) { host(el); log('f3', v0); $effect(() => { log('f3+', d0); return () => { log('f3+ gone'); }; }); untrack(() => { log('f3?', v2.z); }); }
	function p0() { log('expr 0'); return v3; }
	function p1() { log('param 1'); return f0; }
	let shown = $state(true);
	const ops = [
		() => { v2.b.y = 2; },
		() => { v1 = 2; v0 = 0; },
		() => { v2.b = { c: 0 }; },
		() => { v0 = 2; v2.b = { c: 2 }; },
		() => { v0 = 1; v2.a = 1; },
		() => { v0 = 0; v2.b.y = 0; },
		() => { v2.y = 2; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach p0()} use:f0={p1()}></p>{/if}
