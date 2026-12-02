<script>
	import Child from './Child.svelte';

	let show = $state(true);
</script>

<button onclick={() => (show = !show)}>click</button>

{#if show}
	<Child />
{/if}
