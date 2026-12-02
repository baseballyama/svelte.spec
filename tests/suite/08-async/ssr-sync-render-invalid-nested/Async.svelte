<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary>
	<Child />
	{#snippet failed()}
		<p>failed</p>
	{/snippet}
</svelte:boundary>
