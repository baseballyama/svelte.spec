<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	setContext('h', 'c1');
	const c_z = getContext('z');
	let s_a1 = $state('l');
	let s_b1 = $state(c_z);
	let r_r2 = $state();
	if (run()) run().refs.r2 = () => r_r2;
	let r_r3 = $state();
	if (run()) run().refs.r3 = () => r_r3;
	export { s_a1 as a1, s_b1 as b1 };
</script>

<b>{s_a1}</b>
<svelte:boundary>
	<C2 bind:this={r_r2} />
</svelte:boundary>
<svelte:boundary>
	<C3 bind:this={r_r3} />
</svelte:boundary>
