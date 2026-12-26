<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1, b: { c: 1 } });
	let v3 = $state.raw(f2);
	const d0 = $derived(((v0 + v1) % 2));
	function f0(el, arg) { host(el); log('f0', v1); $effect(() => { log('f0+', d0); return () => { log('f0+ gone'); }; }); const made = { update(arg) { method(this === made, arguments, 1); log('f0.update'); $effect(() => { log('f0.update+', v2.z); return () => { log('f0.update+ gone'); }; }); }, destroy() { method(this === made, arguments, 0); log('f0.destroy', v2.b.c); } }; return made; }
	function f1(el, arg) { host(el); log('f1', v2.a); untrack(() => { log('f1?', d0); }); const made = { update(arg) { method(this === made, arguments, 1); log('f1.update'); } }; return made; }
	function f2(el, arg) { host(el); log('f2', v2.a, v2.a); $effect(() => { log('f2+', v2.b.c); return () => { log('f2+ gone'); }; }); return () => { log('f2 gone'); }; }
	function f3(el, arg) { host(el); log('f3', v2.b.c, v2.z); $effect(() => { log('f3+', v2.a); return () => { log('f3+ gone'); }; }); }
	function p0() { log('param 0'); return (v1 % 2); }
	function p1() { log('param 1'); return [v2]; }
	function p2() { log('expr 2'); return f2; }
	let shown = $state(true);
	const ops = [
		() => { v2.b.y = 0; v2.b = { c: 0 }; },
		() => { v0 = 1; v2.a = 0; },
		() => { v2.z = 1; v2.b.c = 2; },
		() => { v2.y = 2; v0 = 3; },
		() => { v3 = null; },
		() => { v1 = 0; v2.b.y = 1; },
		() => { v2.b.c = 0; v0 = 2; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()} use:f1={p1()} {@attach p2()}></p>{/if}
