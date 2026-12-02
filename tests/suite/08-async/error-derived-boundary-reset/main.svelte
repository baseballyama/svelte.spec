<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary>
	<Child />

	{#snippet pending()}pending{/snippet}

	{#snippet failed(_, reset)}
		<button onclick={reset}>reset</button>
	{/snippet}
</svelte:boundary>
