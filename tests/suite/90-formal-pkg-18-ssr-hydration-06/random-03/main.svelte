<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	import C4 from './C4.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('h', 'c0');
	const c_z = getContext('z');
	let s_a0 = $state('l');
	let s_b0 = $state('l');
	let r_r1 = $state();
	if (run()) run().refs.r1 = () => r_r1;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0, s_b0 as b0 };
</script>

<p>{s_b0}</p>
<C1 bind:this={r_r1} />
<C4 q4={c_z} />
<p>{'end'}</p>
