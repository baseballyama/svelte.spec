<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	if (run()) run().attempt++;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
</script>

<svelte:boundary onerror={(e) => note('onerror', e)}>
	<C1 />
	{#snippet failed(e)}{note('failed', e)}<em>{show(e)}</em>{/snippet}
</svelte:boundary>
