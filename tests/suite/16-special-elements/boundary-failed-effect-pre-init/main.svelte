<script>
	import Child from './Child.svelte';
</script>

<div>content before</div>

<svelte:boundary onerror={(e) => console.log('outer onerror ' + e.message)}>
	<svelte:boundary onerror={(e) => console.log('inner onerror ' + e.message)}>
		<Child />

		{#snippet failed(err, reset)}
			<div>An error occurred! {err.message}</div>
			<Child initial={2} />
		{/snippet}
	</svelte:boundary>
	{#snippet failed(err)}<p>outer failed {err.message}</p>{/snippet}
</svelte:boundary>

<div>content after</div>
