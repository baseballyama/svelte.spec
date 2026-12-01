<script>
	import Child from './Child.svelte';
	let show = $state(true);
	let child = $state();
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}<Child bind:this={child} />{/if}
<span>{child === null ? 'null' : child?.name}</span>
