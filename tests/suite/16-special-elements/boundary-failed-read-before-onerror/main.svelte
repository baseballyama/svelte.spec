<script>
	// `chosen` is a plain (non-reactive) variable: changing it does not re-run anything.
	let chosen = true;
	function pick() {
		return chosen ? fallback : null;
	}
	function fail() {
		throw new Error('x');
	}
</script>

{#snippet fallback(e)}<p>failed {e.message}</p>{/snippet}
<svelte:boundary
	failed={pick()}
	onerror={() => {
		chosen = false;
		console.log('onerror');
	}}
>
	{fail()}
</svelte:boundary>
