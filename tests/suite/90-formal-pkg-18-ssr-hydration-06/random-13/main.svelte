<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('h', 'c0');
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
</script>

<i>{p_p}</i>
<u>{'l'}</u>
<svelte:boundary>
	<C1 />
</svelte:boundary>
<p>{'end'}</p>
