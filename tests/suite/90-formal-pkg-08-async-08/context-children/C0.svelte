<script>
	import { getContext, setContext } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import { api, alive } from './api.svelte.js';

	setContext(0, 1);
	setContext(1, 2);
	setContext(0, 3);
	const x0 = await api.load(0);
	const x1 = api.ctx(0, getContext(0));
	const x2 = await api.load(1);
	const x3 = api.ctx(1, getContext(1));
</script>

{#if alive[1]}<C1 />{/if}
{#if alive[2]}<C2 x0={x0} />{/if}
{#if alive[3]}<C3 x3={x3} />{/if}
