<script>
	let n = $state(0);
	function check(v) {
		if (v > 0) throw new Error('n=' + v);
		return v;
	}
</script>

<svelte:boundary>
	{#if true}<p>{check(n)}</p>{/if}
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
<button onclick={() => n++}>inc</button>
