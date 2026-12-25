<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('h', p_p);
	const c_h = getContext('h');
	let s_a0 = $state('l');
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0 };
</script>

<p>{c_h}</p>
<div>
	<p>{'v'}</p>
</div>
<p>{'end'}</p>
