<script>
	import Child from './Child.svelte';
	let child = $state(true);
</script>

<button onclick={() => (child = false)}>destroy</button>
{#if child}<Child />{/if}
