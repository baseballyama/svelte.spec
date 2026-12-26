<script>
	import { getContext, setContext } from 'svelte';
	import C1 from './C1.svelte';
	import { api, alive } from './api.svelte.js';

	const x0 = await (async () => {
		setContext(0, 1);
		const x1 = await api.load(0);
	})();
	const x2 = api.ctx(0, getContext(0));
	(async () => {
		api.say(1);
		setContext(0, 2);
		api.say(2);
	})().catch(api.rejected);
	const x3 = api.ctx(0, getContext(0));
</script>

{#if alive[1]}<C1 />{/if}
