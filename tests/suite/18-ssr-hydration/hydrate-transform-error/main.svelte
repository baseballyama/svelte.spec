<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	import Child from './Child.svelte';
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + String(e))}>
	<Child />
	{#snippet failed(e)}<b>{String(e)}</b>{/snippet}
</svelte:boundary>
