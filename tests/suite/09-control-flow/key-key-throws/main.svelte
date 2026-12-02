<script>
	let n = $state(0);
	function key() {
		if (n === 1) throw new Error('bad key');
		return n;
	}
</script>

<button onclick={() => n++}>next</button>
<svelte:boundary>
	<output>{#key key()}<span>{n}</span>{/key}</output>
	{#snippet failed(error)}<p>{error.message}</p>{/snippet}
</svelte:boundary>
