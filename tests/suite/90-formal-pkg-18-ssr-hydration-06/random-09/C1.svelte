<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	let { q1: p_q1 } = $props();
	const c_h = getContext('h');
	let r_r3 = $state();
	if (run()) run().refs.r3 = () => r_r3;
</script>

<i>{c_h}</i>
<C2 q2={'l'} />
<C3 q3={'v'} bind:this={r_r3} />
