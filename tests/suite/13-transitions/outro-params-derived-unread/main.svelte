<script>
	import Child from './Child.svelte';
	let show = $state(false);
</script>

<button onclick={() => (show = true)}>in</button>
<button onclick={() => (show = false)}>out</button>

{#if show}
	<Child />
{/if}
