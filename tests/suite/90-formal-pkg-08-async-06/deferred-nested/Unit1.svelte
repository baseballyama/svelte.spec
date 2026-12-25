<script>
	import Unit2 from './Unit2.svelte';
	const { api } = $props();
	const { q, run } = api;

	$effect(() => void run(1, () => api.s0));
</script>

<p><b>{await q(0, api.s1)}</b></p>
<svelte:boundary>
	<Unit2 {api} />
	{#snippet pending()}<i>pend:2</i>{/snippet}
</svelte:boundary>
