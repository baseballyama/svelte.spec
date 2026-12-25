<script>
	import Child from './Child.svelte';

	// the code at the start of the message
	const code = (e) => /[a-z]+(_[a-z]+)+/.exec(e.message)?.[0] ?? e.message;
</script>

<svelte:boundary>
	<Child />
	{#snippet failed(e)}<b>{code(e)}</b>{/snippet}
</svelte:boundary>
