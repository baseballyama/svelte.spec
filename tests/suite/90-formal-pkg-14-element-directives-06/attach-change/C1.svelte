<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state.raw(f0);
	function f0(el, arg) { host(el); log('a'); return () => { log('a gone'); }; }
	function p0() { log('expr'); return v0; }
	let shown = $state(true);
	const ops = [
		() => { v0 = 1; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
	{#if shown}<p {@attach p0()}></p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
