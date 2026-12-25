<script>
	const { api } = $props();
	const { q, run } = api;

	$effect(() => void run(0, () => api.s0));
	await q(0, 0);
	$effect(() => void run(1, () => api.s0));
	const x1 = await q(1, 1);
	$effect(() => void run(2, () => api.s0));
</script>

<p><b>{x1}</b></p>
