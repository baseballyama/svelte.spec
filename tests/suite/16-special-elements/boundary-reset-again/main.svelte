<script>
	let fails = $state(true);
	let attempts = 0;
	function check() {
		attempts++;
		if (fails) throw new Error('attempt ' + attempts);
		return 'ok';
	}
	let resets = [];
</script>

<svelte:boundary onerror={(e, reset) => { resets.push(reset); console.log(e.message); }}>
	<p>{check()}</p>
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
<button onclick={() => resets.at(-1)()}>retry</button>
<button onclick={() => { fails = false; resets.at(-1)(); }}>fix</button>
