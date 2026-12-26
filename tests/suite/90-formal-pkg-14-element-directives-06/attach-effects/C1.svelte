<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	function f0(el, arg) { host(el); log('a'); $effect(() => { log('effect', v0); return () => { log('effect gone'); }; }); return () => { log('a gone'); }; }
	function f1(el, arg) { host(el); $effect(() => { log('bad'); throw new Error('boom'); }); }
	function p0() { return f0; }
	function p1() { return f1; }
	let shown = $state(true);
	const ops = [
		() => { v0 = 2; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
	{#if shown}<p {@attach p0()} {@attach p1()}></p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
