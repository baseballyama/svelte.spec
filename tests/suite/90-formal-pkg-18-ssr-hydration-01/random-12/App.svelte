<script>
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = 1 + 2, q = 1 + 2, ...rest } = $props();
	const c = q === 's';
</script>

<b>{rest.q}-{q}</b><span title={p}>{c}</span>{@html '<em>' + (q ? 1 : 2) + '</em>'}<i>{runs}</i>
