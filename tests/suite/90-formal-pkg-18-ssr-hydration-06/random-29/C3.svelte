<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C4 from './C4.svelte';
	let { q3: p_q3 } = $props();
	if (run() && [0].includes(run().attempt)) throw new Error('x3');
	setContext('h', getContext('k'));
	let r_r4 = $state();
	if (run()) run().refs.r4 = () => r_r4;
</script>

<b>{p_q3}</b>
<svelte:boundary>
	<C4 q4={p_q3} bind:this={r_r4} />
</svelte:boundary>
