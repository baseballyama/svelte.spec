<script>
	import Item from './Item.svelte';
	import { format } from './format.js';

	let items = $state(['a', 'b']);
</script>

<ul>
	{#each items as item, i (item)}
		<Item label={format(item, i)} onremove={() => items.splice(i, 1)} />
	{/each}
</ul>
