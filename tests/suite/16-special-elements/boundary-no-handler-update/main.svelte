<script>
	let should_throw = $state(false);
	function fail() {
		const error = new Error('oops');
		error.code = 'spec_update_error';
		throw error;
	}
</script>

<button onclick={() => (should_throw = true)}>throw</button>
<svelte:boundary>
	<p>some content</p>
	{#if should_throw}
		{fail()}
	{/if}
</svelte:boundary>
