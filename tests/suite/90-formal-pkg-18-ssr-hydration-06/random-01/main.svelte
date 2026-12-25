<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('h', getContext('k'));
	const c_h = getContext('h');
	let s_a0 = $state(c_h);
	let r_r1 = $state();
	if (run()) run().refs.r1 = () => r_r1;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0 };
</script>

<i>{'v'}</i>
<svelte:boundary onerror={(e) => note('onerror', e)}>
	<C1 q1={s_a0} bind:this={r_r1} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
<u>{'w'}</u>
<p>{'end'}</p>
