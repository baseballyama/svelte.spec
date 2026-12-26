<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1, b: { c: 1 } });
	let v3 = $state.raw(f2);
	const d0 = $derived(((v0 + v1) % 2));
	function f0(el, arg) { host(el); log('f0'); const made = { update(arg) { method(this === made, arguments, 1); log('f0.update', v2.z, v2.a); $effect(() => { log('f0.update+', v0); return () => { log('f0.update+ gone'); }; }); untrack(() => { log('f0.update?', v2.z); }); }, destroy() { method(this === made, arguments, 0); log('f0.destroy'); } }; return made; }
	function f1(el, arg) { host(el); log('f1'); const made = { update(arg) { method(this === made, arguments, 1); log('f1.update'); } }; return made; }
	function f2(el, arg) { host(el); log('f2', v1); return () => { log('f2 gone'); }; }
	function f3(el, arg) { host(el); log('f3'); untrack(() => { log('f3?', v2.z); }); }
	function p0() { log('param 0'); return v2.b; }
	function p1() { log('expr 1'); return f2; }
	let shown = $state(true);
	const ops = [
		() => { v1 = 0; v2.b.c = 0; },
		() => { v3 = f3; },
		() => { v2.z = 0; v0 = 1; },
		() => { v2.a = 0; v0 = 3; },
		() => { v2.a = 0; v3 = f3; },
		() => { delete v2.y; v2.b.c = 2; },
		() => { v1 = 3; v1 = 0; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f1={p0()} {@attach p1()}></p>{/if}
