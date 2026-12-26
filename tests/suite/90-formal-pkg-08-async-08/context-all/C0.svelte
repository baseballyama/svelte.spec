<script>
	import { getAllContexts, hasContext, setContext } from 'svelte';
	import C1 from './C1.svelte';
	import { api, alive } from './api.svelte.js';

	setContext(0, 1);
	setContext(1, 2);
	const x0 = await api.load(0);
	const x1 = api.ctx(0, hasContext(0) ? getAllContexts().get(0) : undefined);
	const x2 = api.ctx(2, hasContext(2) ? getAllContexts().get(2) : undefined);
	const x3 = $derived(await api.load(1));
	const x4 = api.ctx(1, hasContext(1) ? getAllContexts().get(1) : undefined);
</script>

{#if alive[1]}<C1 />{/if}
