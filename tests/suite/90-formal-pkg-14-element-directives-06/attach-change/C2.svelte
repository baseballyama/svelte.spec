<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(0);
	function f0(el, arg) { host(el); log('a'); v0 = 1; return () => { log('a gone'); }; }
	function f1(el, arg) { host(el); log('b'); return () => { log('b gone'); }; }
	function p0() { log('expr', v0); return (v0 ? f1 : f0); }
	let shown = $state(true);
	const ops = [
		() => { v0 = 2; },
		() => { v0 = 0; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach p0()}></p>{/if}
