<script>
	import { fromStore, writable } from 'svelte/store';

	const store = writable(0);
	const value = fromStore(store);
</script>

<p>{$store}</p>
{#if true}
	{@const doubled = value.current * 2}
	<p>{value.current}, {doubled}</p>
{/if}
<button onclick={() => $store++}>increment</button>
