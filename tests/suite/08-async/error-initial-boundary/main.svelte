<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary>
	<p>{await Promise.reject(new Error('template'))}</p>

	{#snippet failed(error)}
		<p>failed: {error.message}</p>
	{/snippet}
</svelte:boundary>

<svelte:boundary>
	<Child />

	{#snippet failed(error)}
		<p>failed: {error.message}</p>
	{/snippet}
</svelte:boundary>
