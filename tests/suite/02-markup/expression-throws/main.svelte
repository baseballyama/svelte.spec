<script>
	function f() { throw new Error('boom'); }
</script>

<svelte:boundary>
	<p>{f()}</p>
	{#snippet failed(e)}<span>{e.message}</span>{/snippet}
</svelte:boundary>
