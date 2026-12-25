<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('k', 'c0');
	const c_z = getContext('z');
	let s_a0 = $state(c_z);
	let s_b0 = $state('l');
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0, s_b0 as b0 };
</script>

<b>{s_b0}</b>
<svelte:boundary onerror={(e) => note('onerror', e)}>
	<C1 />
</svelte:boundary>
<p>{'end'}</p>
