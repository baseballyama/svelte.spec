<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C2 from './C2.svelte';
	let { q1: p_q1 } = $props();
	setContext('k', p_q1);
	let r_r2 = $state();
	if (run()) run().refs.r2 = () => r_r2;
</script>

<i>{'l'}</i>
<u>{p_q1}</u>
<svelte:boundary>
	<C2 bind:this={r_r2} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
