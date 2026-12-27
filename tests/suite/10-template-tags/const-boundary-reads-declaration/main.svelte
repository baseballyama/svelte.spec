<script>
	let n = $state(1);
</script>

<button onclick={() => n++}>inc</button>
<svelte:boundary>
	{const d = $derived(n * 2)}
	{@const e = d + 1}
	<p>{e}</p>
</svelte:boundary>
