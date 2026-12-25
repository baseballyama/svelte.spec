<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C6 from './C6.svelte';
	let { q5: p_q5 } = $props();
	setContext('k', 'c5');
	if (run() && [0].includes(run().attempt)) throw new Error('x5');
	let r_r6 = $state();
	if (run()) run().refs.r6 = () => r_r6;
</script>

<p>{p_q5}</p>
<svelte:boundary>
	<C6 q6={'l'} bind:this={r_r6} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
