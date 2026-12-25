<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C2 from './C2.svelte';
	let { q1: p_q1 } = $props();
	let s_a1 = $state('l');
	let s_b1 = $state('l');
	let r_r2 = $state();
	if (run()) run().refs.r2 = () => r_r2;
	export { s_a1 as a1, s_b1 as b1 };
</script>

<b>{'w'}</b>
<svelte:boundary>
	<C2 bind:this={r_r2} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
