<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('k', p_q);
	setContext('h', getContext('k'));
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
</script>

<i>{'l'}</i>
<div>
	<b>{'u'}</b>
	<u>{p_q}</u>
	<u>{'u'}</u>
</div>
<div>
	<b>{'l'}</b>
</div>
<p>{'end'}</p>
