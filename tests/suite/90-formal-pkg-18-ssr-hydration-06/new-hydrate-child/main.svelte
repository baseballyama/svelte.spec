<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	if (run()) run().attempt++;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
</script>

<div>
	<b>{'x'}</b>
	<C1 />
</div>
