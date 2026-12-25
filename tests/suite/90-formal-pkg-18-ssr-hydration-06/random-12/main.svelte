<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	import C4 from './C4.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('h', p_p);
	let s_a0 = $state(p_p);
	let r_r1 = $state();
	if (run()) run().refs.r1 = () => r_r1;
	let r_r4 = $state();
	if (run()) run().refs.r4 = () => r_r4;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0 };
</script>

<p>{p_p}</p>
<svelte:boundary>
	<C1 q1={s_a0} bind:this={r_r1} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
<C4 q4={s_a0} bind:this={r_r4} />
<p>{'end'}</p>
