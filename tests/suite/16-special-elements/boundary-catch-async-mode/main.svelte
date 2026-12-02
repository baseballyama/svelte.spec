<script>
	let count = $state(0);
	function check(n) {
		if (n > 0) throw new Error('too high');
		return n;
	}
</script>

<button onclick={() => count++}>+</button>
<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	<p>{check(count)}</p>
	{#snippet failed(e, reset)}<p>failed {e.message}</p>{/snippet}
</svelte:boundary>
