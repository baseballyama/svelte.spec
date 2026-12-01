<script>
	function fail() {
		throw new Error('x');
	}
</script>

<svelte:boundary onerror={(e) => console.log(/svelte_boundary_reset_onerror/.test(e.message))}>
	<svelte:boundary onerror={(e, reset) => reset()}>
		{fail()}
	</svelte:boundary>
	{#snippet failed()}<p>outer failed</p>{/snippet}
</svelte:boundary>
