<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary onerror={(e) => console.log('caught ' + e.message)}>
	<Child />
	{#snippet failed()}
		<p>failed</p>
		<Child />
	{/snippet}
</svelte:boundary>
