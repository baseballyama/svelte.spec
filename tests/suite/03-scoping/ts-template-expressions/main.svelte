<script lang="ts">
	type Item = { id: number; label: string };
	let items: Item[] = $state([{ id: 1, label: 'a' }]);
	let count = $state(0);
</script>

{#each items as item: Item (item.id)}
	{@const upper: string = item.label.toUpperCase()}
	<p>{upper as string}</p>
{/each}

{#snippet show<T>(value: T)}
	<span>{value}</span>
{/snippet}
{@render show<number>(count!)}

<button onclick={(event: MouseEvent) => (count += (event.button as number) + 2)}>inc</button>
