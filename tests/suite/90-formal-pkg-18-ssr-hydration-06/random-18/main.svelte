<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
</script>

<b>{p_q}</b>
<svelte:boundary onerror={(e) => note('onerror', e)}>
	<C1 q1={'l'} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
<p>{'end'}</p>
