<script>
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, q = true, r, ...rest } = $props();
	const c = await (rest.x ?? 'n');
	const d = q === 3;
</script>

<p>{d}-{rest.x}</p><span title={r}>{d}</span><span title={q}>{r}</span>{@html '<em>' + (d ? 1 : 2) + '</em>'}<svelte:head><meta name={rest.q}></svelte:head><i>{runs}</i>
