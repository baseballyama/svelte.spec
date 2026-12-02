<script>
	import Child from './Child.svelte';
	let items = $state([{ v: 'a' }, { v: 'b' }]);
</script>

{#each items as item, i (item)}
	<Child bind:value={items[i].v} />
{/each}
<button class="rev" onclick={() => items.reverse()}>reverse</button>
<output>{items.map((i) => i.v).join(',')}</output>
