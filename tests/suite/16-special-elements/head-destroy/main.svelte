<script>
	import Child from './Child.svelte';
	let show = $state(true);
</script>

{#if show}<Child />{/if}
<button onclick={() => (show = false)}>hide</button>
