<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1, b: { c: 1 } });
	let v3 = $state.raw(f2);
	const d0 = $derived(((v0 + v1) % 2));
	function f0(el, arg) { host(el); log('f0'); const made = { update(arg) { method(this === made, arguments, 1); log('f0.update', v2.b.c, d0); }, destroy() { method(this === made, arguments, 0); log('f0.destroy', d0); } }; return made; }
	function f1(el, arg) { host(el); log('f1'); $effect(() => { log('f1+', v2.b.c); return () => { log('f1+ gone'); }; }); const made = { update(arg) { method(this === made, arguments, 1); log('f1.update', v2.a, v2.z); } }; return made; }
	function f2(el, arg) { host(el); log('f2', v2.a); $effect(() => { log('f2+', v2.a); return () => { log('f2+ gone'); }; }); return () => { log('f2 gone'); }; }
	function f3(el, arg) { host(el); log('f3'); }
	function p0() { log('expr 0'); return ((v0 % 2) ? f2 : f3); }
	function p1() { log('param 1'); return { p: v2.b, q: v1 }; }
	function p2() { log('param 2'); return f0; }
	let shown = $state(true);
	const ops = [
		() => { v2.a = 1; },
		() => { v2.a = 1; v2.y = 2; },
		() => { v3 = null; v2.b = { c: 1 }; },
		() => { v3 = f2; },
		() => { v0 = 3; },
		() => { v0 = 3; },
		() => { v2.b = { c: 1 }; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach p0()} use:f1={p1()} use:f1={p2()}></p>{/if}
