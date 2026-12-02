<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary onerror={(e) => console.log(e instanceof Error)}>
	<Child />
	{#snippet failed()}<div class="error">An error occurred!</div>{/snippet}
</svelte:boundary>
