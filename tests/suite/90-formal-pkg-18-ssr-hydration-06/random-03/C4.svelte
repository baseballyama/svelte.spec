<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C5 from './C5.svelte';
	let { q4: p_q4 } = $props();
	setContext('h', p_q4);
	let s_a4 = $state('l');
	let s_b4 = $state('l');
	let r_r5 = $state();
	if (run()) run().refs.r5 = () => r_r5;
	export { s_a4 as a4, s_b4 as b4 };
</script>

<p>{s_b4}</p>
<svelte:boundary>
	<C5 q5={s_a4} bind:this={r_r5} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
