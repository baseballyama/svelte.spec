<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C2 from './C2.svelte';
	let { q1: p_q1 } = $props();
	setContext('h', 'c1');
	if (run() && [0].includes(run().attempt)) throw new Error('x1');
	const c_k = getContext('k');
	let s_a1 = $state(p_q1);
	let r_r2 = $state();
	if (run()) run().refs.r2 = () => r_r2;
	export { s_a1 as a1 };
</script>

<i>{c_k}</i>
<svelte:boundary>
	<C2 q2={c_k} bind:this={r_r2} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
<u>{'w'}</u>
