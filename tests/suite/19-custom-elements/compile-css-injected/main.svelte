<script>
	import Child from './Child.svelte';

	let show = $state(false);
</script>

<button onclick={() => (show = true)}>show</button>
<p>parent</p>
{#if show}
	<Child />
	<Child />
{/if}
