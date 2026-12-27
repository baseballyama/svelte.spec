<script>
	import { untrack, getAbortSignal } from 'svelte';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
	api.call('untrack', () => untrack(() => api.call('getAbortSignal', () => getAbortSignal())));
</script>

<C1 />
<svelte:boundary>
	{api.none(api.call('getAbortSignal', () => getAbortSignal()))}
	<C3 />
	{#snippet failed(e)}
		{api.none(V[0] = e)}
		{api.none((api.say(V[0]), api.call('getAbortSignal', () => getAbortSignal())))}
		<C5 />
	{/snippet}
</svelte:boundary>
{api.none(api.call('getAbortSignal', () => getAbortSignal()))}
