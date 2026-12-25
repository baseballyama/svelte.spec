<script>
	const { api } = $props();
	const { q, run } = api;

</script>

<p><b>{await q(1, api.s1)}</b></p><u>{$effect.pending()}</u>
