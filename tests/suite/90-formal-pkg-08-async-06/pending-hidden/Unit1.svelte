<script>
	const { api } = $props();
	const { q, run } = api;

	const d0 = $derived($effect.pending() * 10);
	$effect.pre(() => void run(1, () => $effect.pending()));
	$effect.pre(() => void run(2, () => d0));
	$effect(() => void run(3, () => api.s0));
</script>

<p><b>{api.s0}</b><b>{await q(0, api.s0)}</b><b>{await q(1, 5)}</b></p>
