<script>
	import Child from './Child.svelte';

	const items = $state([Promise.resolve('a')]);
	const { promise, resolve } = Promise.withResolvers();
</script>

<button onclick={() => items.push(promise)}>add</button>
<button onclick={() => items.reverse()}>reverse</button>
<button onclick={() => resolve('b')}>resolve</button>

<output>
	{#each items as item (item)}
		<Child label={await item} />
	{/each}
</output>
