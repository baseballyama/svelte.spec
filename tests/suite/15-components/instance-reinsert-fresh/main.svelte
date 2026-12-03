<script>
	import Child from './Child.svelte';
	let show = $state(true);
</script>

<p><button onclick={() => (show = !show)}>toggle</button></p>
{#if show}<Child />{/if}
