<script>
	let n = $state(1);
	function check(v) {
		if (v > 1) throw new Error('fail');
		return '';
	}
</script>

<button onclick={() => n++}>inc</button>
<svelte:boundary>
	{@const x = n * 10}
	{const y = 42}
	{check(n)}
	<p>ok {x} {y}</p>
	{#snippet failed()}<p>failed {x} {y}</p>{/snippet}
</svelte:boundary>
