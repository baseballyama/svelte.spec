<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('h', getContext('k'));
	const c_z = getContext('z');
	let r_r1 = $state();
	if (run()) run().refs.r1 = () => r_r1;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
</script>

<i>{p_q}</i>
<div>
	<i>{c_z}</i>
</div>
<svelte:boundary onerror={(e) => note('onerror', e)}>
	<C1 q1={c_z} bind:this={r_r1} />
</svelte:boundary>
<u>{'l'}</u>
<p>{'end'}</p>
