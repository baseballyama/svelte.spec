<script>
	import { getAbortSignal } from 'svelte';
	import C5 from './C5.svelte';
	import { V, api } from './api.js';

</script>

<svelte:boundary>
	<svelte:boundary>
		{api.none(V[5] = await api.host(4), undefined)}
		{#snippet failed(e)}
			{api.none(V[6] = e)}
			{api.none((api.say(V[6]), api.call('getAbortSignal', () => getAbortSignal())))}
			<C5 />
		{/snippet}
	</svelte:boundary>
	{#snippet failed(e)}
		{api.none(V[7] = e)}
		{api.none((api.say(V[7]), api.call('getAbortSignal', () => getAbortSignal())))}
	{/snippet}
</svelte:boundary>
{api.none(V[8] = await api.host(5), api.call('getAbortSignal', () => getAbortSignal()))}
