<script>
	import Child from './Child.svelte';
	let show = true;
</script>

{#if show}<Child />{/if}
<button on:click={() => (show = !show)}>toggle</button>
