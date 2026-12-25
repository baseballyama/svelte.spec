<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	const c_h = getContext('h');
	let s_a0 = $state('u');
	let s_b0 = $state(c_h);
	let r_r1 = $state();
	if (run()) run().refs.r1 = () => r_r1;
	let r_r4 = $state();
	if (run()) run().refs.r4 = () => r_r4;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0, s_b0 as b0 };
</script>

<i>{s_a0}</i>
<div>
	<b>{s_b0}</b>
	<C1 q1={c_h} bind:this={r_r1} />
	<C3 />
</div>
<u>{p_q}</u>
<svelte:boundary>
	<C4 bind:this={r_r4} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
<p>{'end'}</p>
