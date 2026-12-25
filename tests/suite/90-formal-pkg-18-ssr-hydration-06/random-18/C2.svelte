<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C3 from './C3.svelte';
	if (run() && [0,1].includes(run().attempt)) throw new Error('x2');
	const c_k = getContext('k');
	let r_r3 = $state();
	if (run()) run().refs.r3 = () => r_r3;
</script>

<p>{c_k}</p>
<C3 q3={'l'} bind:this={r_r3} />
