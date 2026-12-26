<script>
	import { getContext, setContext } from 'svelte';
	import C4 from './C4.svelte';
	import { api, alive } from './api.svelte.js';

	const x0 = api.ctx(0, getContext(0));
	setContext(0, 11);
	const x1 = api.ctx(0, getContext(0));
	const x2 = await api.load(2);
	const x3 = api.ctx(0, getContext(0));
	const x4 = api.ctx(1, getContext(1));
	const x5 = $derived(await api.load(3));
	const x6 = api.ctx(0, getContext(0));
	const x7 = api.ctx(2, getContext(2));
</script>

{#if alive[4]}<C4 />{/if}
