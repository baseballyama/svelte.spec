<script>
	import List from './List.svelte';
</script>

<List>
	{#snippet children(item, i)}{i}:{item}{/snippet}
</List>
