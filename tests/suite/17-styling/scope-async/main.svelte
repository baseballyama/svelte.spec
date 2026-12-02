<script>
	let cls = $derived(await Promise.resolve('x'));
	let items = $state([1]);
</script>

<button onclick={() => items.push(items.length + 1)}>add</button>
<p class={cls}>a</p>
{#each items as item}
	<span>{await Promise.resolve(item)}</span>
{/each}

<style>
	.x { color: red; }
	span { font-weight: bold; }
</style>
