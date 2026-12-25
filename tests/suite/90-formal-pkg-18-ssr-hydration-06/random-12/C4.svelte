<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C5 from './C5.svelte';
	let { q4: p_q4 } = $props();
	const c_z = getContext('z');
	let s_a4 = $state(c_z);
	let s_b4 = $state('l');
	let r_r5 = $state();
	if (run()) run().refs.r5 = () => r_r5;
	export { s_a4 as a4, s_b4 as b4 };
</script>

<p>{'u'}</p>
<svelte:boundary onerror={(e) => note('onerror', e)}>
	<C5 q5={'u'} bind:this={r_r5} />
</svelte:boundary>
<u>{s_a4}</u>
