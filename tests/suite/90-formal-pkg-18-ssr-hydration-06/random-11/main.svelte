<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('k', 'c0');
	const c_k = getContext('k');
	const c_h = getContext('h');
	let s_a0 = $state(c_h);
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0 };
</script>

<p>{'w'}</p>
<C1 q1={p_p} />
<u>{c_k}</u>
<p>{'end'}</p>
