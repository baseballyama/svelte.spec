<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C2 from './C2.svelte';
	let { q1: p_q1 } = $props();
	setContext('k', 'c1');
	if (run() && [0].includes(run().attempt)) throw new Error('x1');
</script>

<p>{'l'}</p>
<svelte:boundary onerror={(e) => note('onerror', e)}>
	<C2 />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
