<script>
	let n = $state(0);
	function check(v) {
		if (v > 0) throw new Error('x');
		return v;
	}
</script>

<svelte:boundary onerror={(e) => console.log(['outer onerror', e instanceof TypeError])}>
	<svelte:boundary onerror={false}>
		<p>{check(n)}</p>
		{#snippet failed()}<p>inner failed</p>{/snippet}
	</svelte:boundary>
	{#snippet failed()}<p>outer failed</p>{/snippet}
</svelte:boundary>
<button onclick={() => n++}>inc</button>
