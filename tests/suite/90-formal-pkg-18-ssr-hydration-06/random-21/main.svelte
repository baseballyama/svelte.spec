<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('k', 'c0');
	setContext('h', getContext('k'));
	const c_h = getContext('h');
	let s_a0 = $state(p_q);
	let r_r1 = $state();
	if (run()) run().refs.r1 = () => r_r1;
	let r_r2 = $state();
	if (run()) run().refs.r2 = () => r_r2;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0 };
</script>

<b>{c_h}</b>
<svelte:boundary>
	<C1 bind:this={r_r1} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
<svelte:boundary onerror={(e) => note('onerror', e)}>
	<C2 bind:this={r_r2} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
<p>{'end'}</p>
