<script>
	import Child from './Child.svelte';
</script>

{#each [1] as item, index}{item}<Child bind:index={index} />{/each}
