<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('h', 'c0');
	setContext('h', getContext('k'));
	const c_k = getContext('k');
	let s_a0 = $state(p_q);
	let r_r1 = $state();
	if (run()) run().refs.r1 = () => r_r1;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0 };
</script>

<i>{c_k}</i>
<C1 q1={p_p} bind:this={r_r1} />
<p>{'end'}</p>
