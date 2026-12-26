<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1, b: { c: 1 } });
	let v3 = $state.raw(f2);
	const d0 = $derived(((v0 + v1) % 2));
	function f0(el, arg) { host(el); log('f0', v2.a, v2.b.c); const made = { update(arg) { method(this === made, arguments, 1); log('f0.update'); }, destroy() { method(this === made, arguments, 0); log('f0.destroy', v2.a); } }; return made; }
	function f1(el, arg) { host(el); log('f1'); const made = { update(arg) { method(this === made, arguments, 1); log('f1.update', v2.b.c, d0); $effect(() => { log('f1.update+', v2.a); return () => { log('f1.update+ gone'); }; }); } }; return made; }
	function f2(el, arg) { host(el); log('f2', v2.z); return () => { log('f2 gone'); }; }
	function f3(el, arg) { host(el); log('f3'); }
	function p0() { log('param 0'); return (v1 % 2); }
	function p1() { log('expr 1'); return ((v0 % 2) ? f2 : f3); }
	function p2() { log('expr 2'); return ((v0 % 2) ? f2 : f3); }
	let shown = $state(true);
	const ops = [
		() => { v2.y = 2; },
		() => { v2.b.y = 1; },
		() => { v0 = 0; },
		() => { v2.a = 1; v2.b.c = 0; },
		() => { v0 = 3; v2.b = { c: 0 }; },
		() => { v1 = 0; },
		() => { v2.b.c = 1; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f1={p0()} {@attach p1()} {@attach p2()}></p>{/if}
