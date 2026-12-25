<script>
	const { api } = $props();
	const { q, run } = api;

	$effect(() => void run(0, () => api.s0));
</script>

<p><b>{await q(1, api.s1)}</b></p>
