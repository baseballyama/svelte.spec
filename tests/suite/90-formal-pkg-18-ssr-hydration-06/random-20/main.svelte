<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('h', getContext('k'));
	const c_h = getContext('h');
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
</script>

<p>{c_h}</p>
<u>{p_q}</u>
<p>{'end'}</p>
