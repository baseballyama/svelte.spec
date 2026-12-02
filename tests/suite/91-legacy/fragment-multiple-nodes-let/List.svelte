<script>
	export let items;
</script>

{#each items as item}
	<slot name="row" {item} index={items.indexOf(item)} />
{/each}
