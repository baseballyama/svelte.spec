<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('h', p_q);
	const c_h = getContext('h');
	let s_a0 = $state(c_h);
	let s_b0 = $state('w');
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0, s_b0 as b0 };
</script>

<b>{s_a0}</b>
<u>{s_a0}</u>
<p>{'end'}</p>
