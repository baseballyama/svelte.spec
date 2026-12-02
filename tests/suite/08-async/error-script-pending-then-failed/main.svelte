<script>
	import Child from './Child.svelte';

	const route = {};
</script>

<button onclick={() => route.reject(new Error('x'))}>reject</button>

<svelte:boundary>
	<Child {route} />

	{#snippet pending()}
		<p>pending</p>
	{/snippet}

	{#snippet failed()}
		<p>failed</p>
	{/snippet}
</svelte:boundary>
