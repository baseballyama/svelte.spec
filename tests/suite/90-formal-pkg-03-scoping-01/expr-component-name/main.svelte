<script>
	import Child from './Child.svelte';
	const B = null;
</script>

{#each [Child] as B}<B t={typeof B} />{/each}
