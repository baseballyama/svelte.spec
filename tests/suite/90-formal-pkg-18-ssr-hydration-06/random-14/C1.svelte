<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C2 from './C2.svelte';
	let { q1: p_q1 } = $props();
	setContext('k', p_q1);
	const c_k = getContext('k');
	let r_r2 = $state();
	if (run()) run().refs.r2 = () => r_r2;
</script>

<b>{'l'}</b>
<div>
	<p>{c_k}</p>
	<u>{p_q1}</u>
	<svelte:boundary onerror={(e) => note('onerror', e)}>
		<C2 q2={p_q1} bind:this={r_r2} />
		{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
	</svelte:boundary>
</div>
