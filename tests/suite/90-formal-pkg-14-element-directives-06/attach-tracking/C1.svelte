<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(0);
	function f0(el, arg) { host(el); log('a', v0); v0 = ((v0 % 3) ? (v0 + 1) : v0); return () => { log('gone'); }; }
	function p0() { return f0; }
	let shown = $state(true);
	const ops = [
		() => { v0 = 1; },
		() => { v0 = 6; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p {@attach p0()}></p>{/if}
