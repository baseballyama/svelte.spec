<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(0);
	let v1 = $state.raw(f0);
	let v2 = $state(1);
	const d0 = $derived((v0 % 2));
	function f0(el, arg) { host(el); log('a'); return () => { log('a gone'); }; }
	function f1(el, arg) { host(el); log('b'); return () => { log('b gone'); }; }
	function p0() { log('expr 0', v0); return ((v0 % 3) ? f0 : f1); }
	function p1() { log('expr 1'); return v1; }
	function p2() { log('expr 2', d0); return (v2 ? f1 : false); }
	let shown = $state(true);
	const ops = [
		() => { v0 = 1; },
		() => { v0 = 2; },
		() => { v0 = 4; },
		() => { v0 = 3; },
		() => { v1 = f1; },
		() => { v1 = null; },
		() => { v1 = undefined; },
		() => { v1 = f0; },
		() => { v2 = 0; },
		() => { v2 = 1; v1 = f1; v0 = 5; },
		() => { v1 = f0; v1 = f1; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach p0()} {@attach p1()} {@attach p2()}></p>{/if}
