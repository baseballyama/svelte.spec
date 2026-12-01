<script>
	let n = $state(1);
	function compute(v) {
		console.log('compute ' + v);
		return v * 2;
	}
</script>

<button onclick={() => n++}>inc</button>
{#if true}
	{@const d = compute(n)}
	<p>{d} {d} {d}</p>
{/if}
