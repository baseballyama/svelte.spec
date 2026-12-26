<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1, b: { c: 1 } });
	let v3 = $state.raw(f2);
	const d0 = $derived(((v0 + v1) % 2));
	function f0(el, arg) { host(el); log('f0'); const made = { update(arg) { method(this === made, arguments, 1); log('f0.update', v2.a); untrack(() => { log('f0.update?', v2.b.c); }); }, destroy() { method(this === made, arguments, 0); log('f0.destroy', v2.z); } }; return made; }
	function f1(el, arg) { host(el); log('f1'); $effect(() => { log('f1+', v2.b.c); return () => { log('f1+ gone'); }; }); const made = { update(arg) { method(this === made, arguments, 1); log('f1.update'); } }; return made; }
	function f2(el, arg) { host(el); log('f2', v2.a); return () => { log('f2 gone'); }; }
	function f3(el, arg) { host(el); log('f3'); $effect(() => { log('f3+', v1); return () => { log('f3+ gone'); }; }); }
	function p0() { log('param 0'); return v2.b; }
	function p1() { log('expr 1'); return v3; }
	let shown = $state(true);
	const ops = [
		() => { delete v2.z; v1 = 1; },
		() => { delete v2.y; },
		() => { delete v2.y; v2.b.y = 1; },
		() => { delete v2.z; v2.b = { c: 0 }; },
		() => { v0 = 1; v0 = 0; },
		() => { v2.b.y = 1; },
		() => { v2.b.c = 1; v2.b.c = 0; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f1={p0()} {@attach p1()}></p>{/if}
