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
	const c_h = getContext('h');
	let s_a0 = $state('l');
	let s_b0 = $state(c_h);
	let r_r1 = $state();
	if (run()) run().refs.r1 = () => r_r1;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0, s_b0 as b0 };
</script>

<i>{c_z}</i>
<svelte:boundary>
	<C1 q1={c_z} bind:this={r_r1} />
</svelte:boundary>
<p>{'end'}</p>
