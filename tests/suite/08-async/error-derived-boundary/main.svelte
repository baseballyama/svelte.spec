<script>
	import Child from './Child.svelte';

	let fail = $state(false);
</script>

<button onclick={() => (fail = true)}>fail</button>

<svelte:boundary>
	<Child {fail} />

	{#snippet failed(error)}
		<p>failed: {error.message}</p>
	{/snippet}
</svelte:boundary>
