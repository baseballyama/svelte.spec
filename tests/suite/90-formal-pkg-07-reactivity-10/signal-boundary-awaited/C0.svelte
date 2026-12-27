<script>
	import { getAbortSignal } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
</script>

<svelte:boundary>
	<C1 />
	<C2 />
	{#snippet failed(e)}
		{api.none(V[2] = e)}
		{api.none((api.say(V[2]), api.call('getAbortSignal', () => getAbortSignal())))}
		<C3 />
	{/snippet}
</svelte:boundary>
{api.none(V[4] = await api.host(3), api.call('getAbortSignal', () => getAbortSignal()))}
