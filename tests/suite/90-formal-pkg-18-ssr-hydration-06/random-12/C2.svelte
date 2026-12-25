<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C3 from './C3.svelte';
	setContext('k', 'c2');
	if (run() && [1].includes(run().attempt)) throw new Error('x2');
	let s_a2 = $state('v');
	let r_r3 = $state();
	if (run()) run().refs.r3 = () => r_r3;
	export { s_a2 as a2 };
</script>

<b>{s_a2}</b>
<svelte:boundary>
	<C3 bind:this={r_r3} />
</svelte:boundary>
<u>{s_a2}</u>
