<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('k', p_q);
	const c_h = getContext('h');
	let s_a0 = $state(p_q);
	let s_b0 = $state('l');
	let r_r1 = $state();
	if (run()) run().refs.r1 = () => r_r1;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0, s_b0 as b0 };
</script>

<b>{s_a0}</b>
<div>
	<b>{c_h}</b>
	<u>{c_h}</u>
	<C1 q1={p_q} bind:this={r_r1} />
</div>
<p>{'end'}</p>
