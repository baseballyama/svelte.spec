<script>
	let fail = $state(false);

	function load(fail) {
		return fail ? Promise.reject(new Error('oops')) : Promise.resolve('ok');
	}
</script>

<button onclick={() => (fail = true)}>fail</button>

<svelte:boundary>
	<p>{await load(fail)}</p>

	{#snippet failed(error, reset)}
		<p>failed: {error.message}</p>
	{/snippet}
</svelte:boundary>
