<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import Plain from './Plain.svelte';
	if (run()) run().attempt++;
	setContext('k', 'K');
	if (run()) new Plain({ target: document.createElement('div') });
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
</script>

<p>{'after'}</p>
