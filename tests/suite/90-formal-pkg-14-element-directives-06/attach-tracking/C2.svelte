<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(0);
	function f0(el, arg) { host(el); log('a'); return () => { log('a gone'); }; }
	function f1(el, arg) { host(el); log('b', v0); $effect(() => { log('child'); return () => { log('child gone'); }; }); if (v0) { throw new Error('boom'); } }
	function p0() { return f0; }
	function p1() { return f1; }
	let shown = $state(true);
	const ops = [
		() => { v0 = 1; },
		() => { v0 = 0; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
	{#if shown}<p {@attach p0()} {@attach p1()}></p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
