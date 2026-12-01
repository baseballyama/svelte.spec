<script>
	let n = $state(0);
	function check(v) {
		if (v > 0) throw new Error('x');
		return v;
	}
</script>

<svelte:boundary onerror={(e, reset) => reset()}>
	<p>{check(n)}</p>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<button onclick={() => n++}>inc</button>
