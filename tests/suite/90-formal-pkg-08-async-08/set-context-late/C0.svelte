<script>
	import { getContext, setContext } from 'svelte';
	import C1 from './C1.svelte';
	import { api, alive } from './api.svelte.js';

	setContext(0, 1);
	const x0 = await api.load(0);
	api.say(1);
	setContext(0, 2);
	api.say(2);
</script>

<p id="t0-0">{x0}</p>
{#if alive[1]}<C1 />{/if}
