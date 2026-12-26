<script>
	import C6 from './C6.svelte';
	import { api, alive } from './api.svelte.js';

	api.say(10);
	const x0 = await api.load(0);
	api.say(11);
</script>

{#if alive[6]}<C6 />{/if}
