<script>
	import Child from './Child.svelte';
</script>

{#each [1] as item}<Child bind:item={item} />{/each}
