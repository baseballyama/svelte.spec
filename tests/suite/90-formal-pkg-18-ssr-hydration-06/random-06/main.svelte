<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('h', getContext('k'));
	let s_a0 = $state('l');
	let s_b0 = $state(p_p);
	let r_r1 = $state();
	if (run()) run().refs.r1 = () => r_r1;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0, s_b0 as b0 };
</script>

<i>{'w'}</i>
<svelte:boundary onerror={(e) => note('onerror', e)}>
	<C1 q1={p_p} bind:this={r_r1} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
<u>{s_a0}</u>
<p>{'end'}</p>
