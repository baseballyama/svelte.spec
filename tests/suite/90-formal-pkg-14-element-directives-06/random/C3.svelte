<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1, b: { c: 1 } });
	let v3 = $state.raw(f2);
	const d0 = $derived(((v0 + v1) % 2));
	function f0(el, arg) { host(el); log('f0', d0); untrack(() => { log('f0?', v1); }); const made = { update(arg) { method(this === made, arguments, 1); log('f0.update', v2.a, v0); }, destroy() { method(this === made, arguments, 0); log('f0.destroy'); } }; return made; }
	function f1(el, arg) { host(el); log('f1'); const made = { update(arg) { method(this === made, arguments, 1); log('f1.update', d0, v1); } }; return made; }
	function f2(el, arg) { host(el); log('f2', d0, v0); return () => { log('f2 gone'); }; }
	function f3(el, arg) { host(el); log('f3'); }
	function p0() { log('expr 0'); return f2; }
	function p1() { log('param 1'); return (v1 % 2); }
	let shown = $state(true);
	const ops = [
		() => { v0 = 1; v2.a = 1; },
		() => { v0 = 1; v2.b.c = 0; },
		() => { v2.b.y = 2; v1 = 3; },
		() => { v3 = f2; v2.b.c = 0; },
		() => { v2.b.c = 0; v1 = 0; },
		() => { delete v2.y; },
		() => { v2.b.y = 2; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach p0()} use:f1={p1()}></p>{/if}
