<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('k', p_p);
	let s_a0 = $state('l');
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0 };
</script>

<i>{s_a0}</i>
<svelte:boundary onerror={(e) => note('onerror', e)}>
	<C1 />
</svelte:boundary>
<C2 />
<p>{'end'}</p>
