<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state.raw(f0);
	function f0(el, arg) { host(el); log('a', v0); $effect(() => { log('one', v1); return () => { log('one gone'); }; }); $effect(() => { $effect(() => { log('inner', v1); return () => { log('inner gone'); }; }); return () => { log('outer gone'); }; }); return () => { log('a gone'); }; }
	function f1(el, arg) { host(el); $effect(() => { log('b', v1); return () => { log('b gone'); }; }); }
	function p0() { return v2; }
	function p1() { return f1; }
	let shown = $state(true);
	const ops = [
		() => { v1 = 2; },
		() => { v0 = 2; },
		() => { v0 = 3; v1 = 3; },
		() => { v2 = f1; },
		() => { v1 = 4; },
		() => { v2 = null; },
		() => { v1 = 5; },
		() => { shown = false; },
		() => { v0 = 9; v1 = 9; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach p0()} {@attach p1()}></p>{/if}
