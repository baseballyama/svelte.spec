<script>
	const { api } = $props();
	const { q, run } = api;

	$effect(() => void run(1, () => api.s0));
	$effect(() => void run(2, () => 7));
</script>

<p><b>{api.s0}</b><b>{await q(0, api.s1)}</b></p>
