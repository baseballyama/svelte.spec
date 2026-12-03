<script>
	import Child from './Child.svelte';
	import Sibling from './Sibling.svelte';
	let value = $state(0);
</script>

<!-- the each block updates the item of the existing iteration while the flush traverses the tree -->
{#each [value] as item}
	<Child {item} />
{/each}
<Sibling {value} />
<button onclick={() => value++}>inc</button>
