<script>
	import Child from './Child.svelte';
	let n = 1;
</script>

{#if n}<svelte:self />{/if}
