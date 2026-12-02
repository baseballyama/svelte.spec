<script>
	import './Item.svelte';

	let items = $state(['a', 'b', 'c']);
</script>

<button class="reverse" onclick={() => items.reverse()}>reverse</button>
<button class="drop" onclick={() => items.shift()}>drop</button>
{#each items as item (item)}
	<ce-t-template-each-item label={item}></ce-t-template-each-item>
{/each}
