<script>
	let { n = 1 } = $props();
	let o = $state({ p: 'ok' });
</script>

<button onclick={() => (o = null)}>fail</button>
<svelte:boundary>
	{const y = n + 1}
	{const d = $derived(n + 2)}
	<p>{o.p}</p>
	{#snippet failed()}<b>{y} {d}</b>{/snippet}
</svelte:boundary>
