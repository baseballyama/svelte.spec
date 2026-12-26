<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1, b: { c: 1 } });
	let v3 = $state.raw(f2);
	const d0 = $derived(((v0 + v1) % 2));
	function f0(el, arg) { host(el); log('f0', v2.z, v2.b.c); $effect(() => { log('f0+', d0); return () => { log('f0+ gone'); }; }); const made = { update(arg) { method(this === made, arguments, 1); log('f0.update', v0); $effect(() => { log('f0.update+', v1); return () => { log('f0.update+ gone'); }; }); }, destroy() { method(this === made, arguments, 0); log('f0.destroy', v1, v2.a); } }; return made; }
	function f1(el, arg) { host(el); log('f1'); $effect(() => { log('f1+', v1); return () => { log('f1+ gone'); }; }); const made = { update(arg) { method(this === made, arguments, 1); log('f1.update', v2.z, v2.a); } }; return made; }
	function f2(el, arg) { host(el); log('f2', v2.z, v0); return () => { log('f2 gone'); }; }
	function f3(el, arg) { host(el); log('f3', v1); $effect(() => { log('f3+', v0); return () => { log('f3+ gone'); }; }); }
	function p0() { log('param 0'); return f0; }
	function p1() { log('expr 1'); return ((v0 % 2) ? f2 : f3); }
	function p2() { log('expr 2'); return v3; }
	let shown = $state(true);
	const ops = [
		() => { v2.a = 0; v2.b.y = 2; },
		() => { delete v2.z; v0 = 1; },
		() => { v2.y = 2; },
		() => { v0 = 2; },
		() => { v2.b.c = 1; },
		() => { v3 = null; v2.b = { c: 2 }; },
		() => { v2.b.c = 1; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f1={p0()} {@attach p1()} {@attach p2()}></p>{/if}
