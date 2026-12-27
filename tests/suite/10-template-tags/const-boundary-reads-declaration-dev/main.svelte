<script>
	let { n = 1 } = $props();
</script>

<svelte:boundary>
	{const k = n * 10}
	{@const t = k + n}
	<p>{t}</p>
</svelte:boundary>
