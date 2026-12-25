<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C3 from './C3.svelte';
	let { q2: p_q2 } = $props();
	setContext('k', p_q2);
	setContext('h', getContext('k'));
	let s_a2 = $state('l');
	let r_r3 = $state();
	if (run()) run().refs.r3 = () => r_r3;
	export { s_a2 as a2 };
</script>

<i>{s_a2}</i>
<C3 q3={p_q2} bind:this={r_r3} />
